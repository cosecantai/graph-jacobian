/-
  Section 5, part 1: basic facts on the boundary matrix `M` and Lemma 5.1 (`lem:shapes`).
-/
import Jac8.Defs

open Classical
open Finset

namespace Jac8

variable {V : Type*} [Fintype V]

/-- A lower bound for the sum over ordered edges by the contributions of the edges at two
distinct vertices `v` and `i`. -/
theorem energy_two (G : SimpleGraph V) (g : V → V → ℤ) (hg0 : ∀ x y, 0 ≤ g x y) (v i : V)
    (hvi : v ≠ i) :
    ∑ y ∈ nbrs G v, g v y + ∑ y ∈ nbrs G i, g i y + ∑ x ∈ (nbrs G v).erase i, g x v
      + ∑ x ∈ (nbrs G i).erase v, g x i ≤ ∑ x, ∑ y ∈ nbrs G x, g x y := by
  set F : V → ℤ := fun x => ∑ y ∈ nbrs G x, g x y with hF
  set h : V → ℤ := fun x => (if x = v then F v else 0) + (if x = i then F i else 0)
    + (if x ∈ (nbrs G v).erase i then g x v else 0)
    + (if x ∈ (nbrs G i).erase v then g x i else 0) with hh
  have hsum : ∑ x, h x = ∑ y ∈ nbrs G v, g v y + ∑ y ∈ nbrs G i, g i y
      + ∑ x ∈ (nbrs G v).erase i, g x v + ∑ x ∈ (nbrs G i).erase v, g x i := by
    simp only [hh, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_mem, Finset.univ_inter, hF]
  rw [← hsum]
  apply Finset.sum_le_sum
  intro x _
  have hFnn : ∀ z, 0 ≤ F z := fun z => Finset.sum_nonneg fun y _ => hg0 z y
  by_cases hxv : x = v
  · subst hxv
    have h1 : x ∉ (nbrs G x).erase i := by simp
    have h2 : x ∉ (nbrs G i).erase x := by simp
    simp only [hh, ite_true, ite_eq_right hvi, h1, h2, ite_false, add_zero]
    exact le_refl _
  by_cases hxi : x = i
  · subst hxi
    have h1 : x ∉ (nbrs G v).erase x := by simp
    have h2 : x ∉ (nbrs G x).erase v := by simp
    simp only [hh, ite_true, ite_eq_right hxv, h1, h2, ite_false, add_zero, zero_add]
    exact le_refl _
  simp only [hh, ite_eq_right hxv, ite_eq_right hxi, zero_add]
  have key : ∀ s : Finset V, s ⊆ nbrs G x → ∑ y ∈ s, g x y ≤ F x := fun s hs =>
    Finset.sum_le_sum_of_subset_of_nonneg hs fun y _ _ => hg0 x y
  by_cases hv : G.Adj v x <;> by_cases hi : G.Adj i x
  · have h1 : x ∈ (nbrs G v).erase i := by simp [hxi, hv]
    have h2 : x ∈ (nbrs G i).erase v := by simp [hxv, hi]
    rw [ite_eq_left h1, ite_eq_left h2]
    have := key {v, i} (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · simpa using hv.symm
      · simpa using hi.symm)
    rwa [Finset.sum_pair hvi] at this
  · have h1 : x ∈ (nbrs G v).erase i := by simp [hxi, hv]
    have h2 : x ∉ (nbrs G i).erase v := by simp [hi]
    rw [ite_eq_left h1, ite_eq_right h2, add_zero]
    have := key {v} (by
      intro y hy
      simp only [Finset.mem_singleton] at hy
      subst hy
      simpa using hv.symm)
    rwa [Finset.sum_singleton] at this
  · have h1 : x ∉ (nbrs G v).erase i := by simp [hv]
    have h2 : x ∈ (nbrs G i).erase v := by simp [hxv, hi]
    rw [ite_eq_right h1, ite_eq_left h2, zero_add]
    have := key {i} (by
      intro y hy
      simp only [Finset.mem_singleton] at hy
      subst hy
      simpa using hi.symm)
    rwa [Finset.sum_singleton] at this
  · have h1 : x ∉ (nbrs G v).erase i := by simp [hv]
    have h2 : x ∉ (nbrs G i).erase v := by simp [hi]
    rw [ite_eq_right h1, ite_eq_right h2, zero_add]
    exact hFnn x

namespace Setup

variable (S : Setup V)

theorem ne_v_of_mem_N₁ {i : V} (hi : i ∈ S.N) : i ≠ S.v := by
  rintro rfl
  exact S.B.loopless.irrefl _ (S.mem_N.1 hi)

theorem card_N : S.N.card = S.d := rfl

theorem M_symm (hP : S.PotFacts) (i j : V) : S.M i j = S.M j i := hP.f_symm j i

theorem M_rowsum (hP : S.PotFacts) {i : V} (hi : i ∈ S.N) : ∑ j ∈ S.N, S.M i j = 8 :=
  hP.f_sum i (S.ne_v_of_mem_N₁ hi)

theorem M_off_bounds (hP : S.PotFacts) {i j : V} (hi : i ∈ S.N) (hj : j ∈ S.N) (hij : i ≠ j) :
    1 ≤ S.M i j ∧ S.M i j ≤ S.M i i - 1 := by
  have := hP.f_bounds i j (S.ne_v_of_mem_N₁ hi) (Ne.symm hij) (S.ne_v_of_mem_N₁ hj)
  rw [S.M_symm hP i j]
  exact this

theorem card_erase_N {i : V} (hi : i ∈ S.N) : ((S.N.erase i).card : ℤ) = (S.d : ℤ) - 1 := by
  rw [Finset.card_erase_of_mem hi, S.card_N]
  have : 1 ≤ S.d := by rw [← S.card_N]; exact Finset.card_pos.2 ⟨i, hi⟩
  omega

theorem M_erase_sum (hP : S.PotFacts) {i : V} (hi : i ∈ S.N) :
    ∑ j ∈ S.N.erase i, S.M i j = 8 - S.M i i := by
  have := Finset.add_sum_erase S.N (fun j => S.M i j) hi
  rw [S.M_rowsum hP hi] at this
  linarith

/-- `ω_i = 9 - d - M_ii`. -/
theorem omega_eq (hP : S.PotFacts) {i : V} (hi : i ∈ S.N) :
    ∑ j ∈ S.N.erase i, (S.M i j - 1) = 9 - (S.d : ℤ) - S.M i i := by
  rw [Finset.sum_sub_distrib, S.M_erase_sum hP hi, Finset.sum_const, nsmul_eq_mul,
    S.card_erase_N hi]
  ring

theorem unit_of_diag (hP : S.PotFacts) (h : ∀ i ∈ S.N, 8 - (S.d : ℤ) ≤ S.M i i) :
    S.UnitMatching := by
  intro i hi
  rw [S.omega_eq hP hi]
  linarith [h i hi]

omit [Fintype V] in
theorem sq_of_one_two {t : ℤ} (h1 : 1 ≤ t) (h2 : t ≤ 2) : t ^ 2 = 3 * t - 2 := by
  have : t = 1 ∨ t = 2 := by omega
  rcases this with h | h <;> rw [h] <;> norm_num

/-- The case `d = 4` of Lemma 5.1. -/
theorem diag_ge_four (hP : S.PotFacts) (h4 : S.d = 4) {i : V} (hi : i ∈ S.N) :
    4 ≤ S.M i i := by
  by_contra hlt
  have hd := hP.M_diag (by omega) i hi
  have h3 : S.M i i = 3 := by omega
  have hiv := S.ne_v_of_mem_N₁ hi
  have hfii : S.f i i = 3 := h3
  have hfv : S.f i S.v = 0 := hP.f_v i
  have hen := hP.f_energy i
  have hlow := energy_two S.B (fun x y => (S.f i x - S.f i y) ^ 2) (fun x y => sq_nonneg _)
    S.v i (Ne.symm hiv)
  rw [hen, hfii, hfv] at hlow
  -- the edges at `v`
  have hA : ∑ y ∈ S.N.erase i, (S.f i y) ^ 2 = 9 := by
    have h1 : ∀ y ∈ S.N.erase i, (S.f i y) ^ 2 = 3 * S.M i y - 2 := by
      intro y hy
      have hy' := Finset.mem_erase.1 hy
      have hb := S.M_off_bounds hP hi hy'.2 (Ne.symm hy'.1)
      have : S.f i y = S.M i y := hP.f_symm i y
      rw [this]
      exact sq_of_one_two hb.1 (by omega)
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum,
      S.M_erase_sum hP hi, Finset.sum_const, nsmul_eq_mul, S.card_erase_N hi, h3, h4]
    norm_num
  have hFv : ∑ y ∈ nbrs S.B S.v, (0 - S.f i y) ^ 2 = 9 + 9 := by
    have := Finset.add_sum_erase S.N (fun y => (0 - S.f i y) ^ 2) hi
    have e : ∑ y ∈ S.N.erase i, (0 - S.f i y) ^ 2 = ∑ y ∈ S.N.erase i, (S.f i y) ^ 2 :=
      Finset.sum_congr rfl fun y _ => by ring
    rw [e, hA, hfii] at this
    have hN : nbrs S.B S.v = S.N := rfl
    rw [hN, ← this]
    norm_num
  have hC : ∑ x ∈ (nbrs S.B S.v).erase i, (S.f i x - 0) ^ 2 = 9 := by
    have hN : nbrs S.B S.v = S.N := rfl
    rw [hN, ← hA]
    exact Finset.sum_congr rfl fun y _ => by ring
  -- the edges at `i`
  have hvi : S.v ∈ nbrs S.B i := by
    rw [mem_nbrs]; exact (S.mem_N.1 hi).symm
  have hlap : ∑ y ∈ nbrs S.B i, (S.f i i - S.f i y) = 8 := by
    have := congrFun (hP.lap_f i) i
    rw [lap_apply, dipole_apply] at this
    simpa [hiv] using this
  have hlap' : ∑ y ∈ (nbrs S.B i).erase S.v, (3 - S.f i y) = 5 := by
    have := Finset.add_sum_erase (nbrs S.B i) (fun y => S.f i i - S.f i y) hvi
    simp only [hfii, hfv] at this
    rw [hfii] at hlap
    linarith
  have hcard : (((nbrs S.B i).erase S.v).card : ℤ) ≤ 3 := by
    rw [Finset.card_erase_of_mem hvi]
    have h1 : dg S.B i ≤ 4 := by rw [← h4]; exact S.hmax i
    have h2 : (nbrs S.B i).card = dg S.B i := rfl
    omega
  have hB : 9 ≤ ∑ y ∈ (nbrs S.B i).erase S.v, (3 - S.f i y) ^ 2 := by
    have h1 : ∀ y ∈ (nbrs S.B i).erase S.v, (3 - S.f i y) ^ 2 = 3 * (3 - S.f i y) - 2 := by
      intro y hy
      have hy' := Finset.mem_erase.1 hy
      have hadj : S.B.Adj i y := mem_nbrs.1 hy'.2
      have hb := hP.f_bounds i y hiv (S.B.ne_of_adj hadj).symm hy'.1
      rw [hfii] at hb
      exact sq_of_one_two (by omega) (by omega)
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hlap',
      Finset.sum_const, nsmul_eq_mul]
    linarith
  have hFi : ∑ y ∈ nbrs S.B i, (3 - S.f i y) ^ 2
      = 9 + ∑ y ∈ (nbrs S.B i).erase S.v, (3 - S.f i y) ^ 2 := by
    have := Finset.add_sum_erase (nbrs S.B i) (fun y => (3 - S.f i y) ^ 2) hvi
    simp only [hfv] at this
    rw [← this]
    norm_num
  have hD : ∑ x ∈ (nbrs S.B i).erase S.v, (S.f i x - 3) ^ 2
      = ∑ y ∈ (nbrs S.B i).erase S.v, (3 - S.f i y) ^ 2 :=
    Finset.sum_congr rfl fun y _ => by ring
  rw [hFv, hC, hFi, hD] at hlow
  linarith

theorem shape_mk {a b c : ℤ} {i₁ i₂ i₃ : V} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hN : S.N = {i₁, i₂, i₃}) (ha : S.M i₁ i₂ = a) (hb : S.M i₁ i₃ = b) (hc : S.M i₂ i₃ = c) :
    S.Shape a b c := ⟨i₁, i₂, i₃, h12, h13, h23, hN, ha, hb, hc⟩

theorem shapes_arith (a b c : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h1 : 2 * a + b ≤ 7) (h2 : 2 * a + c ≤ 7) (h3 : 2 * b + a ≤ 7) (h4 : 2 * b + c ≤ 7)
    (h5 : 2 * c + a ≤ 7) (h6 : 2 * c + b ≤ 7) (hu : ¬ (a + b ≤ 3 ∧ a + c ≤ 3 ∧ b + c ≤ 3)) :
    (a = 3 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 3 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 3) ∨
    (a = 1 ∧ b = 2 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 2 ∧ c = 1) ∨
    (a = 2 ∧ b = 2 ∧ c = 2) := by
  have ha3 : a ≤ 3 := by omega
  have hb3 : b ≤ 3 := by omega
  have hc3 : c ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all

set_option linter.unusedVariables false in
/-- Lemma 5.1 (`lem:shapes`). -/
theorem lem51 (hP : S.PotFacts) (hH : S.HarmFacts) (h3 : 3 ≤ S.d) (h6 : S.d ≤ 6) :
    S.UnitMatching ∨ (S.d = 3 ∧ (S.Shape 3 1 1 ∨ S.Shape 1 2 2 ∨ S.Shape 2 2 2)) := by
  have hdiag := hP.M_diag h6
  by_cases h5 : 5 ≤ S.d
  · left
    apply S.unit_of_diag hP
    intro i hi
    have := (hdiag i hi).1
    omega
  by_cases h4 : S.d = 4
  · left
    apply S.unit_of_diag hP
    intro i hi
    have := S.diag_ge_four hP h4 hi
    omega
  have hd3 : S.d = 3 := by omega
  obtain ⟨i₁, i₂, i₃, h12, h13, h23, hN⟩ := Finset.card_eq_three.1 (S.card_N.trans hd3)
  have m1 : i₁ ∈ S.N := by rw [hN]; simp
  have m2 : i₂ ∈ S.N := by rw [hN]; simp
  have m3 : i₃ ∈ S.N := by rw [hN]; simp
  have r1 := S.M_rowsum hP m1
  have r2 := S.M_rowsum hP m2
  have r3 := S.M_rowsum hP m3
  rw [hN, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at r1 r2 r3
  have s21 := S.M_symm hP i₂ i₁
  have s31 := S.M_symm hP i₃ i₁
  have s32 := S.M_symm hP i₃ i₂
  have b12 := S.M_off_bounds hP m1 m2 h12
  have b13 := S.M_off_bounds hP m1 m3 h13
  have b21 := S.M_off_bounds hP m2 m1 (Ne.symm h12)
  have b23 := S.M_off_bounds hP m2 m3 h23
  have b31 := S.M_off_bounds hP m3 m1 (Ne.symm h13)
  have b32 := S.M_off_bounds hP m3 m2 (Ne.symm h23)
  by_cases hu : S.M i₁ i₂ + S.M i₁ i₃ ≤ 3 ∧ S.M i₁ i₂ + S.M i₂ i₃ ≤ 3 ∧
      S.M i₁ i₃ + S.M i₂ i₃ ≤ 3
  · left
    apply S.unit_of_diag hP
    intro i hi
    rw [hN] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> omega
  right
  refine ⟨hd3, ?_⟩
  have hN132 : S.N = {i₁, i₃, i₂} := by
    rw [hN]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hN231 : S.N = {i₂, i₃, i₁} := by
    rw [hN]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hcases : (S.M i₁ i₂ = 3 ∧ S.M i₁ i₃ = 1 ∧ S.M i₂ i₃ = 1) ∨
      (S.M i₁ i₂ = 1 ∧ S.M i₁ i₃ = 3 ∧ S.M i₂ i₃ = 1) ∨
      (S.M i₁ i₂ = 1 ∧ S.M i₁ i₃ = 1 ∧ S.M i₂ i₃ = 3) ∨
      (S.M i₁ i₂ = 1 ∧ S.M i₁ i₃ = 2 ∧ S.M i₂ i₃ = 2) ∨
      (S.M i₁ i₂ = 2 ∧ S.M i₁ i₃ = 1 ∧ S.M i₂ i₃ = 2) ∨
      (S.M i₁ i₂ = 2 ∧ S.M i₁ i₃ = 2 ∧ S.M i₂ i₃ = 1) ∨
      (S.M i₁ i₂ = 2 ∧ S.M i₁ i₃ = 2 ∧ S.M i₂ i₃ = 2) :=
    shapes_arith _ _ _ b12.1 b13.1 b23.1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hu
  rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
    ⟨a, b, c⟩
  · exact Or.inl (S.shape_mk h12 h13 h23 hN a b c)
  · exact Or.inl (S.shape_mk h13 h12 h23.symm hN132 b a (s32.trans c))
  · exact Or.inl (S.shape_mk h23 h12.symm h13.symm hN231 c (s21.trans a) (s31.trans b))
  · exact Or.inr (Or.inl (S.shape_mk h12 h13 h23 hN a b c))
  · exact Or.inr (Or.inl (S.shape_mk h13 h12 h23.symm hN132 b a (s32.trans c)))
  · exact Or.inr (Or.inl (S.shape_mk h23 h12.symm h13.symm hN231 c (s21.trans a) (s31.trans b)))
  · exact Or.inr (Or.inr (S.shape_mk h12 h13 h23 hN a b c))

end Setup

end Jac8
