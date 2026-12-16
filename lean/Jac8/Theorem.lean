/-
  Jacobians of simple graphs of exponent dividing eight: Theorem 1.1 in terms of blocks,
  and Table 1.
-/
import Jac8.Main
import Jac8.Blocks

namespace Jac8

universe u

/-- **Theorem 1.1.** Let `G` be a finite connected simple graph. Then `8 Jac(G) = 0` if and only
if every block of `G` is one of `K₂`, `C₄`, `C₈`, `K₈`, `D`, `F` or a chain `Γ_m^e` with `m ≥ 2`
and `e ∈ {0, 1, 2}`. -/
theorem exponent_eight_iff {V : Type u} [Fintype V] (G : SimpleGraph V) (hc : G.Connected) :
    Killed8 G ↔ ∀ S : Set V, IsBlock G S →
      (Nonempty (G.induce S ≃g (⊤ : SimpleGraph (Fin 2))) ∨ InList (G.induce S)) :=
  killed8_iff_blocks G hc (fun B hB => twoConn_killed8_iff B hB)

/-- **Lemma 2.1 / Theorem 1.1, second part.** The Jacobian of a finite connected simple graph is
the direct sum of the Jacobians of its blocks. -/
theorem jac_direct_sum_blocks {V : Type u} [Fintype V] (G : SimpleGraph V) (hc : G.Connected) :
    Nonempty (Jac G ≃+ ((S : {S : Set V // IsBlock G S}) → JacOn G S.1)) :=
  jac_blocks G hc

/-- `Jac(K₂) = 0`. -/
theorem K2_jac : Subsingleton (Jac (⊤ : SimpleGraph (Fin 2))) :=
  jac_subsingleton _ SimpleGraph.connected_top (by simp)

/-- **Table 1.** The Jacobians of the blocks of Theorem 1.1; `grp h a u` is the group
`(ℤ/8)^h × (ℤ/4)^a × (ℤ/2)^u`. -/
theorem table_one :
    Nonempty (Jac (SimpleGraph.cycleGraph 4) ≃+ grp 0 1 0) ∧
    Nonempty (Jac (SimpleGraph.cycleGraph 8) ≃+ grp 1 0 0) ∧
    Nonempty (Jac (⊤ : SimpleGraph (Fin 8)) ≃+ grp 6 0 0) ∧
    Nonempty (Jac graphD ≃+ grp 2 0 1) ∧
    Nonempty (Jac graphF ≃+ grp 2 0 0) ∧
    (∀ m, 2 ≤ m → Even m → Nonempty (Jac (chain m 0) ≃+ grp (m - 2) 1 0)) ∧
    (∀ m, 2 ≤ m → Odd m → Nonempty (Jac (chain m 0) ≃+ grp (m - 2) 0 2)) ∧
    (∀ m, 2 ≤ m → Nonempty (Jac (chain m 1) ≃+ grp (m - 1) 0 0)) ∧
    (∀ m, 2 ≤ m → Even m → Nonempty (Jac (chain m 2) ≃+ grp (m - 2) 2 0)) ∧
    (∀ m, 2 ≤ m → Odd m → Nonempty (Jac (chain m 2) ≃+ grp (m - 1) 0 1)) := by
  refine ⟨cycle4_jac, cycle8_jac, K8_jac, graphD_jac, graphF_jac, chain_jac_e0_even, ?_,
    chain_jac_e1, chain_jac_e2_even, ?_⟩
  · intro m hm ho
    obtain ⟨k, hk⟩ := ho
    exact chain_jac_e0_odd m (by omega) ⟨k, hk⟩
  · intro m hm ho
    obtain ⟨k, hk⟩ := ho
    exact chain_jac_e2_odd m (by omega) ⟨k, hk⟩

end Jac8
