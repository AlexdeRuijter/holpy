import Lean
/-! Tactics for writing certificates. Not trusted: `Audit.lean` checks what they produce. -/
open Lean Meta Elab Tactic

/-- Unfold the vocabulary, so that the goal is the statement in ordinary Mathlib terms. -/
elab "holpy_unfold" : tactic => liftMetaTactic1 fun g => do
  let t ← instantiateMVars (← g.getType)
  g.replaceTargetDefEq (← Core.betaReduce (← deltaExpand t fun n => n.getRoot == `HolPy))

/-- Prove the goal by the one named theorem, up to unfolding, specialising it, and the order
of variables and hypotheses. Takes a name, never a tactic. -/
macro "holpy_exact " n:ident : tactic =>
  `(tactic| (holpy_unfold; first
    | exact $n | exact @$n
    | (intros; first
      | exact $n | exact propext $n | (apply $n <;> assumption) | exact propext (Iff.symm $n))))
