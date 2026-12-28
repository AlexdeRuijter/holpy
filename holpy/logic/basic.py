# Author: Bohua Zhan

"""Theory loading and the user theory directory.

This module resolves JSON theory files over the theory search path, keeps the
per-user theory cache, and exposes the ``load_theory`` entry point together
with the helpers for a user's own theory directory.
"""

import os
import json
from pathlib import Path

from holpy.kernel import term
from holpy.kernel.term import Var
from holpy.kernel import theory
from holpy.kernel.theory import Theory, TheoryException
from holpy.kernel.thm import Thm
from holpy.kernel import extension
from holpy.server import items
from holpy._paths import user_dir as _user_dir, user_file as _user_file, theory_path, find_theory, _path_listeners

"""
Cache of parsed theories.

The dictionary is indexed by user, and then by theory name.

Each theory stores a 'timestamp' field, for the last modification
time of the corresponding file.

In the contents, instead of each item is the parsed item as
well as the corresponding extension.

"""
theory_cache = dict()

"""
Cache of item mapping.

The dictionary is indexed by user. For each user, it is a
mapping from (ty, name) to (theory_name, timestamp, index).

"""
item_index = dict()

_path_listeners.append(lambda: (theory_cache.clear(), item_index.clear()))

# For each user, the search path that was in force when the metadata was read.
_metadata_path = dict()

def ensure_metadata(username="master"):
    """Read the user's metadata if it was not read yet, or if the search path changed since.

    The search path follows ``HOLPY_THEORY_PATH``, which a running program may change.
    """
    if username not in theory_cache or _metadata_path.get(username) != tuple(theory_path(username)):
        load_metadata(username)

def user_dir(username="master"):
    """Returns directory for the user."""
    return str(_user_dir(username))

def user_file(filename, username="master"):
    """Return json file for the user and given filename."""
    try:
        return str(find_theory(filename, username))
    except FileNotFoundError:
        return str(_user_file(filename, username))

def load_json_data(filename, username="master"):
    """Load json data for the given theory name and user."""
    with open(user_file(filename, username), encoding='utf-8') as f:
        return json.load(f)

def load_metadata(username="master"):
    """For the given user, load metadata for all theory files."""
    theory_cache[username] = dict()
    item_index[username] = dict()
    found = {}
    path = theory_path(username)
    _metadata_path[username] = tuple(path)
    for directory in path:
        if not directory.is_dir():
            continue
        try:
            for entry in os.listdir(directory):
                if entry.endswith('.json'):
                    filename = entry[:-5]
                    if filename not in found:
                        file_path = Path(user_file(filename, username))
                        data = load_json_data(filename, username)
                        timestamp = os.path.getmtime(str(file_path))
                        found[filename] = file_path
                        theory_cache[username][filename] = {
                            'imports': data['imports'],
                            'description': data['description'],
                            'timestamp': timestamp,
                        }
        except OSError:
            continue
    # Immediately check for topological order.
    check_topological_sort(username)

def check_topological_sort(username="master"):
    """For the given user, check the import relations have no cycles."""
    for name in theory_cache[username].keys():
        theory_cache[username][name]['visited'] = False
    
    count = 0
    def dfs(name, path):
        """Perform depth-first search.

        name - current theory name.
        path - list of theory names on the current search path,
               not including the current theory.

        """
        nonlocal count
        if theory_cache[username][name]['visited']:
            return

        if name in path:
            id = path.index(name)
            cycle = path[id:] + (name,)
            raise TheoryException("Cycle in imports: %s" % (', '.join(cycle)))

        for import_name in theory_cache[username][name]['imports']:
            dfs(import_name, path + (name,))
        theory_cache[username][name]['order'] = count
        theory_cache[username][name]['visited'] = True
        count += 1

    for name in sorted(theory_cache[username].keys()):
        if not theory_cache[username][name]['visited']:
            dfs(name, tuple())

def get_import_order(filenames, username="master"):
    """Obtain the order of loading theories for fulfilling
    the imports in the theory given by the list of filenames.

    """
    ensure_metadata(username)

    depend_list = []
    def dfs(name):
        if name in depend_list:
            return
        else:
            for import_name in theory_cache[username][name]['imports']:
                dfs(import_name)
            depend_list.append(name)
    
    for name in filenames:
        dfs(name)

    return depend_list

def load_theory_cache(filename, username="master"):
    """Load the content of the given theory into cache.
    
    Return the theory cache as a dictionary.

    """
    ensure_metadata(username)

    cache = theory_cache[username][filename]
    timestamp = os.path.getmtime(user_file(filename, username))

    if 'timestamp' in cache and timestamp == cache['timestamp'] and 'content' in cache:
        # No need to update cache
        return cache

    # Load all required macros and methods for this file.
    # Make table for this later.
    if filename == 'logic':
        from holpy.prover import z3wrapper  # noqa: F401  (registers macros)
    if filename == 'nat':
        # ``compute`` evaluates from ``nat`` on, so a stored ``compute`` step must be
        # checkable in any theory that has ``nat``, with or without pyproof imported.
        from holpy.macros import compute  # noqa: F401  (registers compute)
    if filename == 'expr':
        from holpy.data import expr  # noqa: F401  (registers macros)
    if filename == 'real':
        from holpy.data import real  # noqa: F401  (registers macros)
        from holpy.macros import linarith, polyarith  # noqa: F401  (registers macros)
        from holpy.macros.mp_arith import macro as _mp_arith  # noqa: F401  (registers mp_arith)
    if filename in ('int', 'rat'):
        from holpy.macros import embedded  # noqa: F401  (registers macros)
    if filename == 'hoare':
        from holpy.imperative import imp  # noqa: F401  (registers methods)

    # Load all imported theories
    depend_list = get_import_order(cache['imports'], username)

    with theory.fresh_theory():
        for prev_name in depend_list:
            prev_cache = load_theory_cache(prev_name, username)
            for item in prev_cache['content']:
                if item.error is None:
                    theory.thy.unchecked_extend(item.get_extension())

        # Use this theory to parse the content of current theory
        cache['timestamp'] = timestamp
        data = load_json_data(filename, username)
        cache['content'] = []
        for index, item in enumerate(data['content']):
            item = items.parse_item(item)
            cache['content'].append(item)
            if item.error is None:
                exts = item.get_extension()
                theory.thy.unchecked_extend(exts)
                for ext in exts:
                    if ext.is_constant():
                        name = ext.ref_name
                    else:
                        name = ext.name
                    item_index[username][(ext.ty, name)] = (filename, timestamp, index)

    return cache

def query_item_index(username, filename, ext_ty, name):
    """Query the item index."""

    # Make sure the theory (and all its dependencies) are indexed
    load_theory_cache(filename, username)

    if (ext_ty, name) in item_index[username]:
        filename, timestamp, index = item_index[username][(ext_ty, name)]
        if timestamp == os.path.getmtime(user_file(filename, username)):
            return filename, index
        else:
            return None
    else:
        return None

def load_theory(filename: str, *, limit=None, username="master"):
    """Load the theory with the given theory name.
    
    Optional limit is a pair (ty, name) specifying the first item
    that should not be loaded.
    
    """
    load_theory_cache(filename, username)
    
    cache = theory_cache[username][filename]

    # Load imported theories
    depend_list = get_import_order(cache['imports'], username)

    theory.thy = theory.EmptyTheory()
    for prev_name in depend_list:
        prev_cache = load_theory_cache(prev_name, username)
        for item in prev_cache['content']:
            if item.error is None:
                theory.thy.unchecked_extend(item.get_extension())

    if limit == 'start':
        return None

    # Take the portion of content up to (and not including) limit
    content = cache['content']
    found_limit = False
    for item in content:
        if limit and item.ty == limit[0] and item.name == limit[1]:
            found_limit = True
            break

        if item.error is None:
            theory.thy.unchecked_extend(item.get_extension())

    if limit and not found_limit:
        raise TheoryException("load_theory: limit %s not found" % str(limit))

    return None
