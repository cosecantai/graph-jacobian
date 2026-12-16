/-
  Section 5 ("The boundary matrix"): Lemma 5.1 (`lem:shapes`), Lemma 5.3 (`lem:excl`),
  equations (5.3), (5.4) and Proposition 5.4 (`prop:cross`).

  The proofs are in `Boundary1` (basic facts on `M`, Lemma 5.1), `Boundary2` (the conductances,
  (4.4), (5.3), Lemma 5.3 (a)), `Boundary3` (Lemma 5.3 (b)–(d)) and `Boundary4` ((5.4) and
  Proposition 5.4).  This file checks that the statements have exactly the required form.
-/
import Jac8.Boundary4

namespace Jac8

variable {V : Type*} [Fintype V]

example (S : Setup V) (hP : S.PotFacts) (hH : S.HarmFacts) (h3 : 3 ≤ S.d) (h6 : S.d ≤ 6) :
    S.UnitMatching ∨ (S.d = 3 ∧ (S.Shape 3 1 1 ∨ S.Shape 1 2 2 ∨ S.Shape 2 2 2)) :=
  Setup.lem51 S hP hH h3 h6

example (S : Setup V) (hP : S.PotFacts) (hH : S.HarmFacts) (h5 : S.d = 5)
    (hu : S.UnitMatching) : ∀ i j, ¬ S.Matched i j :=
  Setup.lem53a S hP hH h5 hu

example (S : Setup V) (hP : S.PotFacts) (hH : S.HarmFacts) (h3 : S.d = 3) : ¬ S.Shape 3 1 1 :=
  Setup.lem53b S hP hH h3

example (S : Setup V) (hP : S.PotFacts) (hH : S.HarmFacts) (h3 : S.d = 3)
    (h : S.Shape 1 2 2) : Nonempty (S.B ≃g chain 2 1) :=
  Setup.lem53c S hP hH h3 h

example (S : Setup V) (hP : S.PotFacts) (hH : S.HarmFacts) (h3 : S.d = 3)
    (h : S.Shape 2 2 2) : Nonempty (S.B ≃g chain 2 2) :=
  Setup.lem53d S hP hH h3 h

example (S : Setup V) (hP : S.PotFacts) (hH : S.HarmFacts) (hs : S.Std) : S.Sec5Facts :=
  Setup.sec5Facts S hP hH hs

end Jac8

#print axioms Jac8.Setup.lem51
#print axioms Jac8.Setup.lem53a
#print axioms Jac8.Setup.lem53b
#print axioms Jac8.Setup.lem53c
#print axioms Jac8.Setup.lem53d
#print axioms Jac8.Setup.sec5Facts
