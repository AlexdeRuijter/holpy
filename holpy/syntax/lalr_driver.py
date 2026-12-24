"""A shorter parse loop for Lark's LALR tables.

HolPy's term grammar has one rule per operator priority, so an atom such as ``x`` passes
through some twenty rules of the form ``?a: b`` before the next token is read. Lark runs
each of them as a full reduction, although their action returns its only child unchanged.
This driver runs the same tables and the same actions, but takes such a chain in one step:
the state at its end depends only on the two topmost states and the next token, so it is
computed once and remembered.

Results and errors are those of Lark's own loop; ``holpy/syntax/tests/lalr_driver_test.py``
compares the two.
"""

from __future__ import annotations

from typing import Any

from lark import Lark, Token
from lark.exceptions import UnexpectedToken

try:
    from lark.parse_tree_builder import ExpandSingleChild
    from lark.parsers.lalr_analysis import Shift
    from lark.parsers.lalr_parser import LALR_Parser, _Parser
    from lark.parsers.lalr_parser_state import ParseConf, ParserState
except ImportError:  # another Lark version, with other internals: keep its own loop
    _available = False
else:
    _available = True


if _available:
    class _Conf(ParseConf):
        """Lark's tables, and the ends of the chains found so far."""

        __slots__ = ("chains",)

    class _State(ParserState):
        """Parser state that skips chains of rules with a single, unchanged child."""

        __slots__ = ()

        def _end_of_chain(self, below: int, top: int, token_type: str) -> int:
            """State on top of ``below`` after all single-child rules that apply at ``top``."""
            states, callbacks = self.parse_conf.states, self.parse_conf.callbacks
            while top != self.parse_conf.end_state:
                action, arg = states[top].get(token_type, (Shift, None))
                if action is Shift or len(arg.expansion) != 1 \
                        or type(callbacks[arg]) is not ExpandSingleChild:
                    break
                top = states[below][arg.origin.name][1]
            return top

        def feed_token(self, token: Token, is_end: bool = False) -> Any:
            if not self.parse_conf.callbacks:
                # Lark asks which tokens would be accepted, for an error message.
                return super().feed_token(token, is_end)
            state_stack, value_stack = self.state_stack, self.value_stack
            states, callbacks = self.parse_conf.states, self.parse_conf.callbacks
            end_state, chains = self.parse_conf.end_state, self.parse_conf.chains
            token_type = token.type

            while True:
                if len(state_stack) > 1:
                    key = (state_stack[-2], state_stack[-1], token_type)
                    top = chains.get(key)
                    if top is None:
                        top = chains[key] = self._end_of_chain(*key)
                    state_stack[-1] = top
                    if is_end and top == end_state:
                        return value_stack[-1]
                state = state_stack[-1]
                try:
                    action, rule = states[state][token_type]
                except KeyError:
                    expected = {s for s in states[state] if s.isupper()}
                    raise UnexpectedToken(token, expected, state=self, interactive_parser=None)

                if action is Shift:
                    assert not is_end
                    state_stack.append(rule)
                    value_stack.append(callbacks[token_type](token) if token_type in callbacks
                                       else token)
                    return None

                size = len(rule.expansion)
                children = value_stack[-size:] if size else []
                if size:
                    del state_stack[-size:]
                    del value_stack[-size:]
                value = callbacks[rule](children)
                state_stack.append(states[state_stack[-1]][rule.origin.name][1])
                value_stack.append(value)

    class _Driver(_Parser):
        """Lark's parser object with :class:`_State` in place of its own state."""

        def __init__(self, parser: _Parser):
            super().__init__(parser.parse_table, parser.callbacks, parser.debug)
            self.chains: dict[tuple[int, int, str], int] = {}

        def parse(self, lexer, start, value_stack=None, state_stack=None,
                  start_interactive=False):
            if start_interactive:
                return super().parse(lexer, start, value_stack, state_stack, True)
            conf = _Conf(self.parse_table, self.callbacks, start)
            conf.chains = self.chains
            return self.parse_from_state(_State(conf, lexer, state_stack, value_stack))


def install(lark: Lark) -> Lark:
    """Make ``lark`` parse with this driver, if its internals are the ones known here."""
    lalr = getattr(lark.parser, "parser", None)
    if _available and type(lalr) is LALR_Parser and type(lalr.parser) is _Parser:
        lalr.parser = _Driver(lalr.parser)
    return lark


__all__ = ["install"]
