/-
  Section 5, part 2: the conductances (4.4), the linear equations for the rows of `8 M⁻¹`,
  the structure of `M` for a unit matching, and (5.3).
-/
import Jac8.Boundary1

open Classical
open Finset

namespace Jac8

variable {V : Type*} [Fintype V]

namespace Setup

variable (S : Setup V)

/-! ### Components -/

theorem mem_U_of_reach {x y : V} (hx : x ∈ S.U) (h : S.IG.Reachable x y) : y ∈ S.U := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, _, hc⟩
  · rw [h]; exact hx
  · exact hc.2.2

theorem touches_of_adj {x i : V} (h : S.B.Adj x i) : S.Touches x i :=
  ⟨x, SimpleGraph.Reachable.refl x, h⟩

theorem touches_of_reach {x y i : V} (h : S.IG.Reachable x y) (ht : S.Touches x i) :
    S.Touches y i := by
  obtain ⟨z, hz, hzi⟩ := ht
  exact ⟨z, h.symm.trans hz, hzi⟩

theorem p_pos_of_touches (hH : S.HarmFacts) {x i : V} (hx : x ∈ S.U) (hi : i ∈ S.N)
    (h : S.Touches x i) : 0 < S.p x i := (hH.p_pos_iff x hx i hi).2 h

theorem p_eq_zero_of_not_touches (hH : S.HarmFacts) {x i : V} (hx : x ∈ S.U) (hi : i ∈ S.N)
    (h : ¬ S.Touches x i) : S.p x i = 0 := by
  have h1 := hH.p_nonneg x hx i hi
  have h2 : ¬ 0 < S.p x i := fun h' => h ((hH.p_pos_iff x hx i hi).1 h')
  exact le_antisymm (not_lt.1 h2) h1

theorem touches_of_p_ne_zero (hH : S.HarmFacts) {x i : V} (hx : x ∈ S.U) (hi : i ∈ S.N)
    (h : S.p x i ≠ 0) : S.Touches x i := by
  by_contra hn
  exact h (S.p_eq_zero_of_not_touches hH hx hi hn)

/-! ### The conductances, (4.4) -/

theorem c_def (i j : V) : S.c i j
    = (if S.B.Adj i j then 1 else 0) + ∑ x ∈ (nbrs S.B i).filter (· ∈ S.U), S.p x j := rfl

theorem c_sum_nonneg (hH : S.HarmFacts) (i : V) {l : V} (hl : l ∈ S.N) :
    0 ≤ ∑ x ∈ (nbrs S.B i).filter (· ∈ S.U), S.p x l :=
  Finset.sum_nonneg fun x hx => hH.p_nonneg x (Finset.mem_filter.1 hx).2 l hl

theorem c_nonneg (hH : S.HarmFacts) (i : V) {l : V} (hl : l ∈ S.N) : 0 ≤ S.c i l := by
  rw [S.c_def]
  have := S.c_sum_nonneg hH i hl
  split_ifs <;> linarith

theorem sum_p_le_c (hH : S.HarmFacts) {i l : V} (hl : l ∈ S.N) (s : Finset V)
    (hs : ∀ x ∈ s, x ∈ S.U ∧ S.B.Adj i x) : ∑ x ∈ s, S.p x l ≤ S.c i l := by
  rw [S.c_def]
  have h1 : ∑ x ∈ s, S.p x l ≤ ∑ x ∈ (nbrs S.B i).filter (· ∈ S.U), S.p x l := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      rw [Finset.mem_filter, mem_nbrs]
      exact ⟨(hs x hx).2, (hs x hx).1⟩
    · intro x hx _
      exact hH.p_nonneg x (Finset.mem_filter.1 hx).2 l hl
  split_ifs <;> linarith

theorem p_le_c (hH : S.HarmFacts) {i l x : V} (hl : l ∈ S.N) (hx : x ∈ S.U)
    (hadj : S.B.Adj i x) : S.p x l ≤ S.c i l := by
  have := S.sum_p_le_c hH hl {x} (by
    intro y hy
    rw [Finset.mem_singleton] at hy
    subst hy
    exact ⟨hx, hadj⟩)
  rwa [Finset.sum_singleton] at this

theorem p_add_le_c (hH : S.HarmFacts) {i l x y : V} (hl : l ∈ S.N) (hx : x ∈ S.U)
    (hadj : S.B.Adj i x) (hy : y ∈ S.U) (hadjy : S.B.Adj i y) (hxy : x ≠ y) :
    S.p x l + S.p y l ≤ S.c i l := by
  have := S.sum_p_le_c hH hl {x, y} (by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨hx, hadj⟩
    · exact ⟨hy, hadjy⟩)
  rwa [Finset.sum_pair hxy] at this

theorem not_adj_of_c_lt_one (hH : S.HarmFacts) {i j : V} (hj : j ∈ S.N) (h : S.c i j < 1) :
    ¬ S.B.Adj i j := by
  intro hadj
  rw [S.c_def, ite_eq_left hadj] at h
  have := S.c_sum_nonneg hH i hj
  linarith

theorem exists_of_c_pos (hH : S.HarmFacts) {i j : V} (hj : j ∈ S.N) (h : 0 < S.c i j)
    (hn : ¬ S.B.Adj i j) : ∃ x ∈ S.U, S.B.Adj i x ∧ S.Touches x j := by
  rw [S.c_def, ite_eq_right hn, zero_add] at h
  by_contra hcon
  have : ∑ x ∈ (nbrs S.B i).filter (· ∈ S.U), S.p x j = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_filter, mem_nbrs] at hx
    apply S.p_eq_zero_of_not_touches hH hx.2 hj
    intro ht
    exact hcon ⟨x, hx.2, hx.1, ht⟩
  linarith

theorem c_sum_le (hH : S.HarmFacts) {i : V} (hi : i ∈ S.N) :
    ∑ l ∈ S.N.erase i, S.c i l ≤ (S.d : ℚ) - 1 := by
  rw [hH.cond_sum i hi]
  have h1 := S.c_sum_nonneg hH i hi
  have h2 : (dg S.B i : ℚ) ≤ (S.d : ℚ) := by exact_mod_cast S.hmax i
  linarith

/-- The case of equality in (4.4). -/
theorem c_tight (hH : S.HarmFacts) {i : V} (hi : i ∈ S.N)
    (h : (S.d : ℚ) - 1 ≤ ∑ l ∈ S.N.erase i, S.c i l) :
    (∀ x ∈ S.U, ¬ S.B.Adj i x) ∧ ∀ l, S.c i l = if S.B.Adj i l then 1 else 0 := by
  rw [hH.cond_sum i hi] at h
  have h1 := S.c_sum_nonneg hH i hi
  have h2 : (dg S.B i : ℚ) ≤ (S.d : ℚ) := by exact_mod_cast S.hmax i
  have h0 : ∑ x ∈ (nbrs S.B i).filter (· ∈ S.U), S.p x i = 0 := by linarith
  have hno : ∀ x ∈ S.U, ¬ S.B.Adj i x := by
    intro x hx hadj
    have hmem : x ∈ (nbrs S.B i).filter (· ∈ S.U) := by
      rw [Finset.mem_filter, mem_nbrs]; exact ⟨hadj, hx⟩
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun y hy =>
      hH.p_nonneg y (Finset.mem_filter.1 hy).2 i hi)).1 h0 x hmem
    have := S.p_pos_of_touches hH hx hi (S.touches_of_adj hadj.symm)
    linarith
  refine ⟨hno, fun l => ?_⟩
  rw [S.c_def]
  have : (nbrs S.B i).filter (· ∈ S.U) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    rw [Finset.mem_filter, mem_nbrs] at hx
    exact hno x hx.2 hx.1
  rw [this, Finset.sum_empty, add_zero]

/-- Row `i` of `(L_N - Cᵀ P) M = 8 I`, with the diagonal entry eliminated by (4.3). -/
theorem lin_eq (hH : S.HarmFacts) {i j : V} (hi : i ∈ S.N) (hj : j ∈ S.N) :
    (S.M i j : ℚ) + ∑ l ∈ S.N.erase i, S.c i l * ((S.M i j : ℚ) - S.M l j)
      = if i = j then 8 else 0 := by
  have h1 := hH.cond_identity i hi j hj
  have h2 := hH.cond_sum i hi
  rw [← h1]
  have h3 : (dg S.B i : ℚ) - ∑ x ∈ (nbrs S.B i).filter (· ∈ S.U), S.p x i
      = 1 + ∑ l ∈ S.N.erase i, S.c i l := by rw [h2]; ring
  rw [h3]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-! ### The matrix `M` for a unit matching -/

theorem matched_symm (hP : S.PotFacts) {i j : V} (h : S.Matched i j) : S.Matched j i :=
  ⟨h.2.1, h.1, h.2.2.1.symm, (S.M_symm hP j i).trans h.2.2.2⟩

theorem M_sub_one_nonneg (hP : S.PotFacts) {i : V} (hi : i ∈ S.N) :
    ∀ l ∈ S.N.erase i, 0 ≤ S.M i l - 1 := by
  intro l hl
  have hl' := Finset.mem_erase.1 hl
  have := (S.M_off_bounds hP hi hl'.2 (Ne.symm hl'.1)).1
  omega

theorem M_le_two (hP : S.PotFacts) (hu : S.UnitMatching) {i j : V} (hi : i ∈ S.N)
    (hj : j ∈ S.N) (hij : i ≠ j) : S.M i j ≤ 2 := by
  have h1 := hu i hi
  have h2 := Finset.single_le_sum (S.M_sub_one_nonneg hP hi)
    (Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩)
  omega

theorem M_off' (hP : S.PotFacts) (hu : S.UnitMatching) {i j : V} (hi : i ∈ S.N)
    (hj : j ∈ S.N) (hij : i ≠ j) : S.M i j = if S.Matched i j then 2 else 1 := by
  have h1 := S.M_le_two hP hu hi hj hij
  have h2 := (S.M_off_bounds hP hi hj hij).1
  by_cases hm : S.Matched i j
  · rw [ite_eq_left hm]; exact hm.2.2.2
  · rw [ite_eq_right hm]
    have : S.M i j ≠ 2 := fun h => hm ⟨hi, hj, hij, h⟩
    omega

theorem M_eq_one (hP : S.PotFacts) (hu : S.UnitMatching) {i j : V} (hi : i ∈ S.N)
    (hj : j ∈ S.N) (hij : i ≠ j) (hm : ¬ S.Matched i j) : S.M i j = 1 := by
  rw [S.M_off' hP hu hi hj hij, ite_eq_right hm]

theorem matched_unique (hP : S.PotFacts) (hu : S.UnitMatching) {i j l : V}
    (h1 : S.Matched i j) (h2 : S.Matched i l) : j = l := by
  by_contra hne
  have hi := h1.1
  have hsub : ({j, l} : Finset V) ⊆ S.N.erase i := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_erase.2 ⟨h1.2.2.1.symm, h1.2.1⟩
    · exact Finset.mem_erase.2 ⟨h2.2.2.1.symm, h2.2.1⟩
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun x hx _ => S.M_sub_one_nonneg hP hi x hx)
  rw [Finset.sum_pair hne, h1.2.2.2, h2.2.2.2] at h3
  have := hu i hi
  omega

theorem M_diag' (hP : S.PotFacts) (hu : S.UnitMatching) {i : V} (hi : i ∈ S.N) :
    S.M i i = if ∃ j, S.Matched i j then 8 - (S.d : ℤ) else 9 - (S.d : ℤ) := by
  have hω := S.omega_eq hP hi
  by_cases hm : ∃ j, S.Matched i j
  · rw [ite_eq_left hm]
    obtain ⟨j, hj⟩ := hm
    have h1 := hu i hi
    have h2 := Finset.single_le_sum (S.M_sub_one_nonneg hP hi)
      (Finset.mem_erase.2 ⟨hj.2.2.1.symm, hj.2.1⟩)
    rw [hj.2.2.2] at h2
    omega
  · rw [ite_eq_right hm]
    have h0 : ∑ j ∈ S.N.erase i, (S.M i j - 1) = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      have hl' := Finset.mem_erase.1 hl
      rw [S.M_eq_one hP hu hi hl'.2 (Ne.symm hl'.1) (fun h => hm ⟨l, h⟩)]
      norm_num
    omega

theorem M_diag_matched (hP : S.PotFacts) (hu : S.UnitMatching) {i j : V}
    (h : S.Matched i j) : S.M i i = 8 - (S.d : ℤ) := by
  rw [S.M_diag' hP hu h.1, ite_eq_left ⟨j, h⟩]

/-- A matched pair forces `k ≥ 3`. -/
theorem d_le_five_of_matched (hP : S.PotFacts) (hu : S.UnitMatching) (h6 : S.d ≤ 6) {i j : V}
    (h : S.Matched i j) : S.d ≤ 5 := by
  have h1 := S.M_diag_matched hP hu h
  have h2 := (hP.M_diag h6 i h.1).1
  omega

/-! ### The conductances for a unit matching, (5.3) -/

theorem k_ge_two (h6 : S.d ≤ 6) : (2 : ℚ) ≤ 8 - (S.d : ℚ) := by
  have : (S.d : ℚ) ≤ 6 := by exact_mod_cast h6
  linarith

theorem card_erase_erase {i j : V} (hi : i ∈ S.N) (hj : j ∈ S.N) (hij : i ≠ j) :
    (((S.N.erase i).erase j).card : ℚ) = (S.d : ℚ) - 2 := by
  have h1 : 1 < S.N.card := Finset.one_lt_card.2 ⟨i, hi, j, hj, hij⟩
  have h2 : ((S.N.erase i).erase j).card + 2 = S.d := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, hj⟩),
      Finset.card_erase_of_mem hi, ← S.card_N]
    omega
  have h3 := congrArg (Nat.cast : ℕ → ℚ) h2
  push_cast at h3
  linarith

/-- The equation of row `i` at the column `j` of a matched pair `{j, j'}` not containing `i`. -/
theorem c_eq_partner (hP : S.PotFacts) (hH : S.HarmFacts) (hu : S.UnitMatching) {i j j' : V}
    (hi : i ∈ S.N) (hm : S.Matched j j') (hij : i ≠ j) (hij' : i ≠ j') :
    1 + S.c i j * (1 - (8 - (S.d : ℚ))) - S.c i j' = 0 := by
  have hj := hm.1
  have hj' := hm.2.1
  have hnm : ¬ S.Matched i j := fun h =>
    hij' (S.matched_unique hP hu (S.matched_symm hP h) hm)
  have e := S.lin_eq hH hi hj
  rw [ite_eq_right hij, S.M_eq_one hP hu hi hj hij hnm] at e
  have hsum : ∑ l ∈ S.N.erase i, S.c i l * (((1 : ℤ) : ℚ) - S.M l j)
      = S.c i j * (1 - (8 - (S.d : ℚ))) + S.c i j' * (1 - 2) := by
    rw [Finset.sum_eq_add j j' hm.2.2.1]
    · rw [S.M_diag_matched hP hu hm, (S.matched_symm hP hm).2.2.2]
      push_cast
      ring
    · intro l hl hne
      have hl' := Finset.mem_erase.1 hl
      have : S.M l j = 1 := S.M_eq_one hP hu hl'.2 hj hne.1
        (fun h => hne.2 (S.matched_unique hP hu (S.matched_symm hP h) hm))
      rw [this]
      push_cast
      ring
    · intro h
      exact absurd (Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩) h
    · intro h
      exact absurd (Finset.mem_erase.2 ⟨Ne.symm hij', hj'⟩) h
  rw [hsum] at e
  push_cast at e
  linarith

/-- (5.3), different classes. -/
theorem c_diff' (hP : S.PotFacts) (hH : S.HarmFacts) (h6 : S.d ≤ 6) (hu : S.UnitMatching)
    {i j : V} (hi : i ∈ S.N) (hj : j ∈ S.N) (hns : ¬ S.SameClass i j) :
    S.c i j = 1 / (8 - (S.d : ℚ)) := by
  have hk := S.k_ge_two h6
  have hij : i ≠ j := fun h => hns (Or.inl h)
  have hnm : ¬ S.Matched i j := fun h => hns (Or.inr h)
  by_cases hp : ∃ j', S.Matched j j'
  · obtain ⟨j', hm⟩ := hp
    have hij' : i ≠ j' := by
      rintro rfl
      exact hnm (S.matched_symm hP hm)
    have e1 := S.c_eq_partner hP hH hu hi hm hij hij'
    have e2 := S.c_eq_partner hP hH hu hi (S.matched_symm hP hm) hij' hij
    have hd5 : (S.d : ℚ) ≤ 5 := by exact_mod_cast S.d_le_five_of_matched hP hu h6 hm
    have heq : S.c i j = S.c i j' := by
      have : (S.c i j - S.c i j') * (6 - (S.d : ℚ)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    rw [← heq] at e1
    rw [eq_div_iff (by linarith)]
    linarith
  · have e := S.lin_eq hH hi hj
    rw [ite_eq_right hij, S.M_eq_one hP hu hi hj hij hnm] at e
    have hsum : ∑ l ∈ S.N.erase i, S.c i l * (((1 : ℤ) : ℚ) - S.M l j)
        = S.c i j * (1 - (9 - (S.d : ℚ))) := by
      rw [Finset.sum_eq_single j]
      · rw [S.M_diag' hP hu hj, ite_eq_right hp]
        push_cast
        ring
      · intro l hl hne
        have hl' := Finset.mem_erase.1 hl
        have : S.M l j = 1 := S.M_eq_one hP hu hl'.2 hj hne
          (fun h => hp ⟨l, S.matched_symm hP h⟩)
        rw [this]
        push_cast
        ring
      · intro h
        exact absurd (Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩) h
    rw [hsum] at e
    push_cast at e
    rw [eq_div_iff (by linarith)]
    linarith

/-- For a matched pair `{i, j}` the other conductances at `i` are `1 / k`. -/
theorem c_other (hP : S.PotFacts) (hH : S.HarmFacts) (h6 : S.d ≤ 6) (hu : S.UnitMatching)
    {i j l : V} (hm : S.Matched i j) (hl : l ∈ (S.N.erase i).erase j) :
    S.c i l = 1 / (8 - (S.d : ℚ)) := by
  have hl1 := Finset.mem_erase.1 hl
  have hl2 := Finset.mem_erase.1 hl1.2
  apply S.c_diff' hP hH h6 hu hm.1 hl2.2
  rintro (h | h)
  · exact hl2.1 h.symm
  · exact hl1.1 (S.matched_unique hP hu h hm)

/-- (5.3), matched pairs. -/
theorem c_matched' (hP : S.PotFacts) (hH : S.HarmFacts) (h6 : S.d ≤ 6) (hu : S.UnitMatching)
    {i j : V} (hm : S.Matched i j) :
    S.c i j = 1 / (8 - (S.d : ℚ)) + 8 / ((8 - (S.d : ℚ)) * (6 - (S.d : ℚ))) := by
  have hi := hm.1
  have hj := hm.2.1
  have hij := hm.2.2.1
  have hd5 : (S.d : ℚ) ≤ 5 := by exact_mod_cast S.d_le_five_of_matched hP hu h6 hm
  have e := S.lin_eq hH hi hj
  rw [ite_eq_right hij, hm.2.2.2] at e
  have hsum : ∑ l ∈ S.N.erase i, S.c i l * (((2 : ℤ) : ℚ) - S.M l j)
      = S.c i j * (2 - (8 - (S.d : ℚ))) + ((S.d : ℚ) - 2) * (1 / (8 - (S.d : ℚ))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, hj⟩)]
    congr 1
    · rw [S.M_diag_matched hP hu (S.matched_symm hP hm)]
      push_cast
      ring
    · have : ∀ l ∈ (S.N.erase i).erase j, S.c i l * (((2 : ℤ) : ℚ) - S.M l j)
          = 1 / (8 - (S.d : ℚ)) := by
        intro l hl
        have hl1 := Finset.mem_erase.1 hl
        have hl2 := Finset.mem_erase.1 hl1.2
        have hM : S.M l j = 1 := S.M_eq_one hP hu hl2.2 hj hl1.1 (fun h =>
          hl2.1 (S.matched_unique hP hu (S.matched_symm hP h) (S.matched_symm hP hm)))
        rw [hM, S.c_other hP hH h6 hu hm hl]
        push_cast
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
        S.card_erase_erase hi hj hij]
  rw [hsum] at e
  push_cast at e
  have hk : (8 - (S.d : ℚ)) ≠ 0 := by linarith
  have hk2 : (6 - (S.d : ℚ)) ≠ 0 := by linarith
  have e' : S.c i j * (6 - (S.d : ℚ)) = 2 + ((S.d : ℚ) - 2) * (1 / (8 - (S.d : ℚ))) := by
    linarith
  rw [eq_div_of_mul_eq hk2 e']
  field_simp
  ring

/-- Lemma 5.3 (a). -/
theorem lem53a (hP : S.PotFacts) (hH : S.HarmFacts) (h5 : S.d = 5)
    (hu : S.UnitMatching) : ∀ i j, ¬ S.Matched i j := by
  intro i j hm
  have hi := hm.1
  have hj := hm.2.1
  have hij := hm.2.2.1
  have h6 : S.d ≤ 6 := by omega
  have hd : (S.d : ℚ) = 5 := by exact_mod_cast h5
  have hcij := S.c_matched' hP hH h6 hu hm
  rw [hd] at hcij
  have hothers : ∀ l ∈ (S.N.erase i).erase j, S.c i l = 1 / 3 := by
    intro l hl
    rw [S.c_other hP hH h6 hu hm hl, hd]
    norm_num
  have hcard := S.card_erase_erase hi hj hij
  rw [hd] at hcard
  have hsum : ∑ l ∈ S.N.erase i, S.c i l = 4 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, hj⟩),
      Finset.sum_congr rfl hothers, Finset.sum_const, nsmul_eq_mul, hcard, hcij]
    norm_num
  have ht := S.c_tight hH hi (by rw [hsum, hd]; norm_num)
  have hne : ((S.N.erase i).erase j).Nonempty := by
    rw [← Finset.card_pos]
    have : (((S.N.erase i).erase j).card : ℚ) ≠ 0 := by rw [hcard]; norm_num
    exact Nat.pos_of_ne_zero (by exact_mod_cast this)
  obtain ⟨l, hl⟩ := hne
  have h1 := hothers l hl
  have h2 := ht.2 l
  rw [h1] at h2
  split_ifs at h2 <;> norm_num at h2

end Setup

end Jac8
