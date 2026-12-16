/-
  Pure group theory about `grp h a u = (ℤ/8)^h × (ℤ/4)^a × (ℤ/2)^u`.
-/
import Jac8.Defs

namespace Jac8

theorem grp_killed (h a u : ℕ) (x : grp h a u) : (8 : ℕ) • x = 0 := by
  obtain ⟨f, g, k⟩ := x
  have h8 : ∀ y : ZMod 8, (8 : ℕ) • y = 0 := by decide
  have h4 : ∀ y : ZMod 4, (8 : ℕ) • y = 0 := by decide
  have h2 : ∀ y : ZMod 2, (8 : ℕ) • y = 0 := by decide
  exact Prod.ext (funext fun i => h8 (f i))
    (Prod.ext (funext fun i => h4 (g i)) (funext fun i => h2 (k i)))

theorem grp_card (h a u : ℕ) : Nat.card (grp h a u) = 2 ^ (3 * h + 2 * a + u) := by
  rw [Nat.card_eq_fintype_card]
  simp only [grp, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [pow_add, pow_add, pow_mul, pow_mul, mul_assoc]
  norm_num

/-- The `k`-torsion of `grp h a u` is the product of the coordinatewise `k`-torsions. -/
def torEquiv (k h a u : ℕ) : {x : grp h a u // k • x = 0} ≃
    (Fin h → {y : ZMod 8 // k • y = 0}) × (Fin a → {y : ZMod 4 // k • y = 0}) ×
      (Fin u → {y : ZMod 2 // k • y = 0}) where
  toFun x := (fun i => ⟨x.1.1 i, congrFun (congrArg Prod.fst x.2) i⟩,
    fun i => ⟨x.1.2.1 i, congrFun (congrArg (fun z => z.2.1) x.2) i⟩,
    fun i => ⟨x.1.2.2 i, congrFun (congrArg (fun z => z.2.2) x.2) i⟩)
  invFun p := ⟨(fun i => (p.1 i).1, fun i => (p.2.1 i).1, fun i => (p.2.2 i).1),
    Prod.ext (funext fun i => (p.1 i).2)
      (Prod.ext (funext fun i => (p.2.1 i).2) (funext fun i => (p.2.2 i).2))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem tor_card (k h a u : ℕ) : Nat.card {x : grp h a u // k • x = 0} =
    Nat.card {y : ZMod 8 // k • y = 0} ^ h * (Nat.card {y : ZMod 4 // k • y = 0} ^ a *
      Nat.card {y : ZMod 2 // k • y = 0} ^ u) := by
  rw [Nat.card_congr (torEquiv k h a u)]
  simp only [Nat.card_prod, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem tor2_card (h a u : ℕ) : Nat.card {x : grp h a u // 2 • x = 0} = 2 ^ (h + a + u) := by
  have h8 : Nat.card {y : ZMod 8 // 2 • y = 0} = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  have h4 : Nat.card {y : ZMod 4 // 2 • y = 0} = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  have h2 : Nat.card {y : ZMod 2 // 2 • y = 0} = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [tor_card, h8, h4, h2, pow_add, pow_add, mul_assoc]

theorem tor4_card (h a u : ℕ) :
    Nat.card {x : grp h a u // 4 • x = 0} = 2 ^ (2 * h + 2 * a + u) := by
  have h8 : Nat.card {y : ZMod 8 // 4 • y = 0} = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  have h4 : Nat.card {y : ZMod 4 // 4 • y = 0} = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  have h2 : Nat.card {y : ZMod 2 // 4 • y = 0} = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [tor_card, h8, h4, h2, pow_add, pow_add, pow_mul, pow_mul, mul_assoc]
  norm_num

/-- The profile is an isomorphism invariant. -/
theorem grp_profile_unique {h a u h' a' u' : ℕ} (e : grp h a u ≃+ grp h' a' u') :
    h = h' ∧ a = a' ∧ u = u' := by
  have tor : ∀ k : ℕ, Nat.card {x : grp h a u // k • x = 0} =
      Nat.card {x : grp h' a' u' // k • x = 0} := fun k =>
    Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
      constructor
      · intro hx
        show k • e x = 0
        rw [← map_nsmul, hx, map_zero]
      · intro hx
        have : e (k • x) = e 0 := by rw [map_nsmul, map_zero]; exact hx
        exact e.injective this)
  have hc := Nat.card_congr e.toEquiv
  have h2 := tor 2
  have h4 := tor 4
  rw [grp_card, grp_card] at hc
  rw [tor2_card, tor2_card] at h2
  rw [tor4_card, tor4_card] at h4
  have e1 := Nat.pow_right_injective (le_refl 2) hc
  have e2 := Nat.pow_right_injective (le_refl 2) h2
  have e3 := Nat.pow_right_injective (le_refl 2) h4
  omega

/-- Trivial group. -/
theorem grp_zero_equiv (A : Type*) [AddCommGroup A] [Subsingleton A] :
    Nonempty (A ≃+ grp 0 0 0) := by
  have : Unique A := uniqueOfSubsingleton 0
  have : Unique (grp 0 0 0) := ⟨⟨0⟩, fun x => Prod.ext (Subsingleton.elim _ _)
    (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
  exact ⟨AddEquiv.ofUnique⟩

end Jac8

#print axioms Jac8.grp_killed
#print axioms Jac8.grp_card
#print axioms Jac8.grp_profile_unique
#print axioms Jac8.grp_zero_equiv
