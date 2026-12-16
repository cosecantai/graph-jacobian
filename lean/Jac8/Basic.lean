/-
  Basic facts about the Laplacian and the Jacobian.
-/
import Jac8.Defs

namespace Jac8

variable {V : Type*} [Fintype V]

theorem mem_zeroSum {w : V → ℤ} : w ∈ zeroSum V ↔ ∑ x, w x = 0 := Iff.rfl

/-- Sums over neighbours as sums over all vertices. -/
theorem sum_nbrs {M : Type*} [AddCommMonoid M] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) (g : V → M) :
    ∑ y ∈ nbrs G x, g y = ∑ y, if G.Adj x y then g y else 0 := by
  classical
  unfold nbrs
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun y _ => by split_ifs <;> rfl

theorem lap_apply' [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℤ) (x : V) :
    lap G z x = ∑ y, if G.Adj x y then z x - z y else 0 := by
  rw [lap_apply, sum_nbrs]

theorem sum_lap (G : SimpleGraph V) (z : V → ℤ) : ∑ x, lap G z x = 0 := by
  classical
  simp only [lap_apply']
  have h1 : ∑ x, ∑ y, (if G.Adj x y then z x - z y else 0)
      = ∑ x, ∑ y, (if G.Adj x y then z y - z x else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [G.adj_comm y x]
  have h2 : ∑ x, ∑ y, (if G.Adj x y then z x - z y else 0)
      + ∑ x, ∑ y, (if G.Adj x y then z y - z x else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs <;> ring
  omega

theorem lap_mem_zeroSum (G : SimpleGraph V) (z : V → ℤ) : lap G z ∈ zeroSum V := sum_lap G z

/-- The Laplacian as a homomorphism into the zero-sum vectors. -/
noncomputable def lapZ (G : SimpleGraph V) : (V → ℤ) →+ zeroSum V :=
  (lap G).codRestrict (zeroSum V) (lap_mem_zeroSum G)

@[simp] theorem lapZ_coe (G : SimpleGraph V) (z : V → ℤ) : ((lapZ G z : zeroSum V) : V → ℤ) = lap G z :=
  rfl

theorem mem_lapSub {G : SimpleGraph V} {w : zeroSum V} :
    w ∈ lapSub G ↔ ∃ z, lap G z = (w : V → ℤ) := by
  simp [lapSub, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]

theorem lapZ_mem_lapSub (G : SimpleGraph V) (z : V → ℤ) : lapZ G z ∈ lapSub G :=
  mem_lapSub.2 ⟨z, rfl⟩

/-- The class of a zero-sum vector in the Jacobian. -/
noncomputable def Jac.mk (G : SimpleGraph V) : zeroSum V →+ Jac G := QuotientAddGroup.mk' (lapSub G)

theorem Jac.mk_surjective (G : SimpleGraph V) : Function.Surjective (Jac.mk G) :=
  QuotientAddGroup.mk'_surjective _

theorem Jac.mk_eq_zero {G : SimpleGraph V} {w : zeroSum V} :
    Jac.mk G w = 0 ↔ ∃ z, lap G z = (w : V → ℤ) := by
  rw [← mem_lapSub]
  exact QuotientAddGroup.eq_zero_iff w

/-- Homomorphisms out of the Jacobian. -/
noncomputable def Jac.lift (G : SimpleGraph V) {A : Type*} [AddCommGroup A] (φ : zeroSum V →+ A)
    (h : ∀ z, φ (lapZ G z) = 0) : Jac G →+ A :=
  QuotientAddGroup.lift (lapSub G) φ (by
    intro w hw
    obtain ⟨z, hz⟩ := mem_lapSub.1 hw
    have : w = lapZ G z := Subtype.ext hz.symm
    rw [AddMonoidHom.mem_ker, this]
    exact h z)

@[simp] theorem Jac.lift_mk (G : SimpleGraph V) {A : Type*} [AddCommGroup A] (φ : zeroSum V →+ A)
    (h : ∀ z, φ (lapZ G z) = 0) (w : zeroSum V) : Jac.lift G φ h (Jac.mk G w) = φ w := rfl

/-- First isomorphism theorem for the Jacobian: a surjective homomorphism from the zero-sum
vectors whose kernel is the image of the Laplacian. -/
noncomputable def Jac.equivOfKer (G : SimpleGraph V) {A : Type*} [AddCommGroup A]
    (φ : zeroSum V →+ A) (hs : Function.Surjective φ) (h0 : ∀ z, φ (lapZ G z) = 0)
    (hk : ∀ w : zeroSum V, φ w = 0 → ∃ z, lap G z = (w : V → ℤ)) : Jac G ≃+ A :=
  have hker : lapSub G = φ.ker := by
    ext w
    rw [AddMonoidHom.mem_ker]
    constructor
    · intro hw
      obtain ⟨z, hz⟩ := mem_lapSub.1 hw
      have : w = lapZ G z := Subtype.ext hz.symm
      rw [this]; exact h0 z
    · intro hw
      exact mem_lapSub.2 (hk w hw)
  (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hs)

/-- A surjective homomorphism from the Jacobian onto a group that is at least as large is an
isomorphism. -/
theorem Jac.nonempty_equiv_of_surjective (G : SimpleGraph V) {A : Type*} [AddCommGroup A]
    [Finite (Jac G)] (φ : zeroSum V →+ A) (hs : Function.Surjective φ)
    (h0 : ∀ z, φ (lapZ G z) = 0) (hc : Nat.card (Jac G) ≤ Nat.card A) :
    Nonempty (Jac G ≃+ A) := by
  have hsurj : Function.Surjective (Jac.lift G φ h0) := by
    intro a
    obtain ⟨w, hw⟩ := hs a
    exact ⟨Jac.mk G w, by simpa using hw⟩
  exact ⟨AddEquiv.ofBijective (Jac.lift G φ h0) (hsurj.bijective_of_nat_card_le hc)⟩

/-! ### Annihilation by `8` -/

open Classical in
/-- The vector `e_p - e_q`. -/
noncomputable def unitDipole (p q : V) : zeroSum V :=
  ⟨fun x => (if x = p then 1 else 0) - (if x = q then 1 else 0), by
    rw [mem_zeroSum]; simp [Finset.sum_sub_distrib]⟩

theorem eight_unitDipole (p q : V) : ((8 • unitDipole p q : zeroSum V) : V → ℤ) = dipole p q := by
  classical
  funext x
  simp only [unitDipole, dipole, AddSubgroup.coe_nsmul, Pi.smul_apply, nsmul_eq_mul]
  split_ifs <;> norm_num

theorem killed8_iff_pot8 (G : SimpleGraph V) : Killed8 G ↔ Pot8 G := by
  classical
  constructor
  · intro h p q
    have h1 : Jac.mk G (8 • unitDipole p q) = 0 := by
      rw [map_nsmul]; exact h _
    obtain ⟨z, hz⟩ := Jac.mk_eq_zero.1 h1
    exact ⟨z, hz.trans (eight_unitDipole p q)⟩
  · intro h x
    obtain ⟨w, rfl⟩ := Jac.mk_surjective G x
    rw [← map_nsmul, Jac.mk_eq_zero]
    rcases isEmpty_or_nonempty V with hV | ⟨⟨q⟩⟩
    · exact ⟨0, funext fun x => (hV.false x).elim⟩
    · choose zf hz using fun p => h p q
      refine ⟨∑ p, (w : V → ℤ) p • zf p, ?_⟩
      rw [map_sum]
      funext x
      have hw : ∑ p, (w : V → ℤ) p = 0 := w.2
      simp only [map_zsmul, hz, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dipole,
        AddSubgroup.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      by_cases hx : x = q
      · have h8 : ∑ y, 8 * (w : V → ℤ) y = 0 := by rw [← Finset.mul_sum, hw, mul_zero]
        simp [hx, h8, mul_comm]
      · simp [hx, mul_comm]

/-! ### Invariance under isomorphism -/

section Iso

variable {V' : Type*} [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- Transport of functions along a graph isomorphism. -/
def relabel (e : G ≃g G') : (V → ℤ) →+ (V' → ℤ) where
  toFun w := fun x' => w (e.symm x')
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype V] [Fintype V'] in
@[simp] theorem relabel_apply (e : G ≃g G') (w : V → ℤ) (x' : V') :
    relabel e w x' = w (e.symm x') := rfl

theorem lap_relabel (e : G ≃g G') (z : V → ℤ) : lap G' (relabel e z) = relabel e (lap G z) := by
  classical
  funext x'
  simp only [relabel_apply, lap_apply']
  rw [← Equiv.sum_comp e.toEquiv]
  refine Finset.sum_congr rfl fun y _ => ?_
  have : G'.Adj x' (e y) ↔ G.Adj (e.symm x') y := by
    conv_lhs => rw [← e.apply_symm_apply x']
    exact e.map_adj_iff
  simp [this]

theorem relabel_mem (e : G ≃g G') {w : V → ℤ} (hw : w ∈ zeroSum V) : relabel e w ∈ zeroSum V' := by
  rw [mem_zeroSum] at *
  simp only [relabel_apply]
  exact (Equiv.sum_comp e.symm.toEquiv w).trans hw

omit [Fintype V] [Fintype V'] in
theorem relabel_symm_relabel (e : G ≃g G') (w : V → ℤ) : relabel e.symm (relabel e w) = w := by
  funext x; simp

omit [Fintype V] [Fintype V'] in
theorem relabel_relabel_symm (e : G ≃g G') (w : V' → ℤ) : relabel e (relabel e.symm w) = w := by
  funext x; simp

/-- Isomorphic graphs have isomorphic Jacobians. -/
noncomputable def Jac.congr (e : G ≃g G') : Jac G ≃+ Jac G' :=
  Jac.equivOfKer G
    ((Jac.mk G').comp (((relabel e).comp (zeroSum V).subtype).codRestrict (zeroSum V')
      (fun w => relabel_mem e w.2)))
    (by
      intro x
      obtain ⟨w, rfl⟩ := Jac.mk_surjective G' x
      refine ⟨⟨relabel e.symm w, relabel_mem e.symm w.2⟩, ?_⟩
      simp only [AddMonoidHom.comp_apply]
      congr 1
      exact Subtype.ext (relabel_relabel_symm e _))
    (by
      intro z
      simp only [AddMonoidHom.comp_apply]
      rw [Jac.mk_eq_zero]
      exact ⟨relabel e z, lap_relabel e z⟩)
    (by
      intro w hw
      simp only [AddMonoidHom.comp_apply] at hw
      obtain ⟨z', hz'⟩ := Jac.mk_eq_zero.1 hw
      refine ⟨relabel e.symm z', ?_⟩
      rw [lap_relabel, hz']
      exact relabel_symm_relabel e _)

theorem Pot8.of_iso (e : G ≃g G') (h : Pot8 G) : Pot8 G' := by
  classical
  intro p q
  obtain ⟨z, hz⟩ := h (e.symm p) (e.symm q)
  refine ⟨relabel e z, ?_⟩
  rw [lap_relabel, hz]
  funext x'
  simp only [relabel_apply, dipole, EmbeddingLike.apply_eq_iff_eq]

theorem Killed8.of_iso (e : G ≃g G') (h : Killed8 G) : Killed8 G' :=
  (killed8_iff_pot8 G').2 (((killed8_iff_pot8 G).1 h).of_iso e)

end Iso

/-- A group isomorphic to the Jacobian and annihilated by `8` shows `Killed8`. -/
theorem Killed8.of_equiv {G : SimpleGraph V} {A : Type*} [AddCommGroup A] (e : Jac G ≃+ A)
    (hA : ∀ a : A, (8 : ℕ) • a = 0) : Killed8 G := by
  intro x
  apply e.injective
  rw [map_nsmul, map_zero]
  exact hA _

end Jac8
