# Author: Bohua Zhan

"""Output theory to JSON file."""

from pathlib import Path

from holpy.kernel.term import get_vars
from holpy.kernel import proof
from holpy.logic import basic
from holpy.proofs.jsonio import write_theory
from holpy.server import items
from holpy.syntax import printer

class JSONTheory():
    def __init__(self, name, imports, description):
        self.name = name
        self.imports = imports
        self.description = description
        self.content = []

    def export_proof_json(self, item):
        str_th = printer.print_thm(item.th, proof=True) if item.th else ""
        str_args = printer.print_str_args(item.rule, item.args, item.th, proof=True)
        res = {
            'id': str(item.id),
            'th': str_th,
            'rule': item.rule,
            'args': str_args,
            'prevs': [str(prev) for prev in item.prevs]
        }
        if item.subproof:
            return [res] + sum([self.export_proof_json(i) for i in item.subproof.items], [])
        else:
            return [res]

    def add_theorem(self, name, th, prf):
        """Add a theorem with proof to the file."""

        assert len(th.hyps) == 0, "add_theorem"
        vars = dict((v.name, str(v.T)) for v in get_vars(th.prop))
        data = {
            "name": name,
            "ty": "thm",
            "prop": items.export_term(th.prop),
            "vars": vars,
            "num_gaps": 0,
            "proof": sum([self.export_proof_json(item) for item in prf.items], []),
        }
        self.content.append(data)

    def export_json(self, folder=None):
        """Write the theory to `folder`, or else to the user's theories."""
        data = {
            "name": self.name,
            "imports": self.imports,
            "description": self.description,
            "content": self.content
        }
        path = Path(folder) / (self.name + ".json") if folder else basic.user_file(self.name)
        write_theory(path, data)
