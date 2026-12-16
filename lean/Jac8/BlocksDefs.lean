/-
  Blocks of a graph (definitions for Lemma 2.1 and Theorem 1.1).
-/
import Jac8.Defs

namespace Jac8

variable {V : Type*}

/-- The subgraph of `G` induced on `S` is connected: any two vertices of `S` are joined by a
walk inside `S`. -/
def ConnOn (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ S

/-- `S` has at least two vertices and induces a connected subgraph without a cut vertex. -/
def NoCut (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Nontrivial ∧ ConnOn G S ∧ ∀ c, ConnOn G (S \ {c})

/-- `S` is (the vertex set of) a block of `G`: a maximal set inducing a connected subgraph
without a cut vertex. -/
def IsBlock (G : SimpleGraph V) (S : Set V) : Prop :=
  NoCut G S ∧ ∀ T : Set V, S ⊆ T → NoCut G T → T = S

/-- The Jacobian of the subgraph induced on `S`. -/
noncomputable abbrev JacOn [Finite V] (G : SimpleGraph V) (S : Set V) : Type _ :=
  @Jac S (Fintype.ofFinite S) (G.induce S)

end Jac8
