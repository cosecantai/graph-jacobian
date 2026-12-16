/-
  Section 5, part 4: equation (5.4) and Proposition 5.4 (`prop:cross`).
-/
import Jac8.Boundary3

open Classical
open Finset

namespace Jac8

variable {V : Type*} [Fintype V]

theorem not_int_between (n : ℤ) (q : ℚ) (h : (n : ℚ) = 1 + q) (h0 : 0 < q) (h1 : q < 1) :
    False := by
  have a1 : ((1 : ℤ) : ℚ) < n := by push_cast; linarith
  have a2 : (n : ℚ) < ((2 : ℤ) : ℚ) := by push_cast; linarith
  have b1 : (1 : ℤ) < n := by exact_mod_cast a1
  have b2 : n < (2 : ℤ) := by exact_mod_cast a2
  omega

theorem pair_arith (a b k : ℚ) (hk : 2 < k) (hA : a ≤ 1 / k) (hB : b ≤ 1 / k)
    (hf : 1 ≤ a * (k - 1) + b) : a = 1 / k ∧ b = 1 / k := by
  have hk0 : 0 < k := by linarith
  rw [le_div_iff₀ hk0] at hA hB
  have h1 := mul_le_mul_of_nonneg_right hf hk0.le
  have h2 := mul_le_mul_of_nonneg_right hA (show (0 : ℚ) ≤ k - 1 by linarith)
  have hb : 1 ≤ b * k := by nlinarith
  have ha : 1 ≤ a * k := by
    by_contra hlt
    push Not at hlt
    have := mul_pos (show (0 : ℚ) < 1 - a * k by linarith) (show (0 : ℚ) < k - 1 by linarith)
    nlinarith
  constructor
  · rw [eq_div_iff hk0.ne']; linarith
  · rw [eq_div_iff hk0.ne']; linarith

namespace Setup

variable (S : Setup V)

theorem sameClass_symm (hP : S.PotFacts) {i j : V} (h : S.SameClass i j) : S.SameClass j i :=
  h.elim (fun h => Or.inl h.symm) (fun h => Or.inr (S.matched_symm hP h))

/-- (5.4). -/
theorem f_eq' (hH : S.HarmFacts) {x j : V} (hx : x ∈ S.U) (hj : j ∈ S.N) :
    (S.f j x : ℚ) = 1 + ∑ i ∈ S.N, S.p x i * ((S.M i j : ℚ) - 1) := by
  rw [hH.f_eq_pM x hx j hj]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hH.p_sum x hx]
  ring

theorem fX_single (hP : S.PotFacts) (hH : S.HarmFacts) (hu : S.UnitMatching) {x j : V}
    (hx : x ∈ S.U) (hj : j ∈ S.N) (hno : ¬ ∃ j', S.Matched j j') :
    (S.f j x : ℚ) = 1 + S.p x j * (8 - (S.d : ℚ)) := by
  rw [S.f_eq' hH hx hj, Finset.sum_eq_single j]
  · rw [S.M_diag' hP hu hj, ite_eq_right hno]
    push_cast
    ring
  · intro l hl hne
    rw [S.M_eq_one hP hu hl hj hne (fun h => hno ⟨l, S.matched_symm hP h⟩)]
    push_cast
    ring
  · intro h
    exact absurd hj h

theorem fX_pair (hP : S.PotFacts) (hH : S.HarmFacts) (hu : S.UnitMatching) {x j j' : V}
    (hx : x ∈ S.U) (hm : S.Matched j j') :
    (S.f j x : ℚ) = 1 + S.p x j * (7 - (S.d : ℚ)) + S.p x j' := by
  rw [S.f_eq' hH hx hm.1, Finset.sum_eq_add j j' hm.2.2.1]
  · rw [S.M_diag_matched hP hu hm, (S.matched_symm hP hm).2.2.2]
    push_cast
    ring
  · intro l hl hne
    rw [S.M_eq_one hP hu hl hm.1 hne.1
      (fun h => hne.2 (S.matched_unique hP hu (S.matched_symm hP h) hm))]
    push_cast
    ring
  · intro h
    exact absurd hm.1 h
  · intro h
    exact absurd hm.2.1 h

theorem p_lt_one (hP : S.PotFacts) (hH : S.HarmFacts) {x i : V} (hx : x ∈ S.U)
    (hi : i ∈ S.N) : S.p x i < 1 := by
  obtain ⟨a, ha, b, hb, hab, ta, tb⟩ := hP.touches_two x hx
  have key : ∀ a ∈ S.N, a ≠ i → S.Touches x a → S.p x i < 1 := by
    intro a ha hai ta
    have hpos := S.p_pos_of_touches hH hx ha ta
    have hsub : ({i, a} : Finset V) ⊆ S.N := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h <;> rw [h] <;> assumption
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun z hz _ => hH.p_nonneg x hx z hz)
    rw [Finset.sum_pair (Ne.symm hai), hH.p_sum x hx] at this
    linarith
  by_cases hai : a = i
  · exact key b hb (fun h => hab (hai.trans h.symm)) tb
  · exact key a ha hai ta

/-- Proposition 5.4 (a). -/
theorem touch_pair' (hP : S.PotFacts) (hH : S.HarmFacts) (hu : S.UnitMatching) {x i j : V}
    (hx : x ∈ S.U) (hm : S.Matched i j) (ht : S.Touches x i) : S.Touches x j := by
  by_contra hn
  have h0 := S.p_eq_zero_of_not_touches hH hx hm.2.1 hn
  have hf := S.fX_pair hP hH hu hx (S.matched_symm hP hm)
  rw [h0, zero_mul, add_zero] at hf
  exact not_int_between _ _ hf (S.p_pos_of_touches hH hx hm.1 ht) (S.p_lt_one hP hH hx hm.1)

/-- Proposition 5.4 (b). -/
theorem f_ge_two' (hP : S.PotFacts) (hH : S.HarmFacts) (h6 : S.d ≤ 6) (hu : S.UnitMatching)
    {x j : V} (hx : x ∈ S.U) (hj : j ∈ S.N) (ht : S.Touches x j) : 2 ≤ S.f j x := by
  have hpos := S.p_pos_of_touches hH hx hj ht
  have hk := S.k_ge_two h6
  have h1 : ((1 : ℤ) : ℚ) < S.f j x := by
    push_cast
    by_cases hp : ∃ j', S.Matched j j'
    · obtain ⟨j', hm⟩ := hp
      rw [S.fX_pair hP hH hu hx hm]
      have h5 : (S.d : ℚ) ≤ 5 := by exact_mod_cast S.d_le_five_of_matched hP hu h6 hm
      have := hH.p_nonneg x hx j' hm.2.1
      have := mul_pos hpos (show (0 : ℚ) < 7 - S.d by linarith)
      linarith
    · rw [S.fX_single hP hH hu hx hj hp]
      have := mul_pos hpos (show (0 : ℚ) < 8 - S.d by linarith)
      linarith
  have h2 : (1 : ℤ) < S.f j x := by exact_mod_cast h1
  omega

theorem nonadj' (hP : S.PotFacts) (hH : S.HarmFacts) (h6 : S.d ≤ 6) (hu : S.UnitMatching)
    {i j : V} (hi : i ∈ S.N) (hj : j ∈ S.N) (hns : ¬ S.SameClass i j) : ¬ S.B.Adj i j := by
  apply S.not_adj_of_c_lt_one hH hj
  rw [S.c_diff' hP hH h6 hu hi hj hns]
  have hk := S.k_ge_two h6
  rw [div_lt_one (by linarith)]
  linarith

theorem exists_nbr (hP : S.PotFacts) (hH : S.HarmFacts) (h6 : S.d ≤ 6) (hu : S.UnitMatching)
    {i j : V} (hi : i ∈ S.N) (hj : j ∈ S.N) (hns : ¬ S.SameClass i j) :
    ∃ x ∈ S.U, S.B.Adj i x ∧ S.Touches x j := by
  apply S.exists_of_c_pos hH hj _ (S.nonadj' hP hH h6 hu hi hj hns)
  rw [S.c_diff' hP hH h6 hu hi hj hns]
  have hk := S.k_ge_two h6
  exact one_div_pos.2 (by linarith)

/-- Part of (5.5): the harmonic measure of a neighbour of `i` on the class of `j`. -/
theorem p_eq_of_nbr (hP : S.PotFacts) (hH : S.HarmFacts) (h6 : S.d ≤ 6) (hu : S.UnitMatching)
    {i j l x : V} (hi : i ∈ S.N) (hj : j ∈ S.N) (hns : ¬ S.SameClass i j) (hx : x ∈ S.U)
    (hadj : S.B.Adj i x) (ht : S.Touches x j) (hl : S.SameClass j l) :
    S.p x l = 1 / (8 - (S.d : ℚ)) := by
  have hk := S.k_ge_two h6
  have hfge := S.f_ge_two' hP hH h6 hu hx hj ht
  have hfge' : ((2 : ℤ) : ℚ) ≤ S.f j x := by exact_mod_cast hfge
  push_cast at hfge'
  have hpj := S.p_le_c hH hj hx hadj
  rw [S.c_diff' hP hH h6 hu hi hj hns] at hpj
  by_cases hp : ∃ j', S.Matched j j'
  · obtain ⟨j', hm⟩ := hp
    have hns' : ¬ S.SameClass i j' := by
      rintro (h | h)
      · rw [← h] at hm
        exact hns (Or.inr (S.matched_symm hP hm))
      · exact hns (Or.inl
          (S.matched_unique hP hu (S.matched_symm hP h) (S.matched_symm hP hm)))
    have hpj' := S.p_le_c hH hm.2.1 hx hadj
    rw [S.c_diff' hP hH h6 hu hi hm.2.1 hns'] at hpj'
    have hf := S.fX_pair hP hH hu hx hm
    have h5 : (S.d : ℚ) ≤ 5 := by exact_mod_cast S.d_le_five_of_matched hP hu h6 hm
    have key := pair_arith (S.p x j) (S.p x j') (8 - (S.d : ℚ)) (by linarith) hpj hpj'
      (by rw [hf] at hfge'; linarith)
    rcases hl with h | h
    · rw [← h]; exact key.1
    · rw [← S.matched_unique hP hu hm h]; exact key.2
  · have hlj : j = l := by
      rcases hl with h | h
      · exact h
      · exact absurd ⟨l, h⟩ hp
    rw [← hlj]
    have hf := S.fX_single hP hH hu hx hj hp
    rw [hf] at hfge'
    rw [le_div_iff₀ (by linarith)] at hpj
    rw [eq_div_iff (by linarith)]
    linarith

/-- Part of (5.5): `i` has only one interior neighbour whose component touches `j`. -/
theorem nbr_unique' (hP : S.PotFacts) (hH : S.HarmFacts) (h6 : S.d ≤ 6) (hu : S.UnitMatching)
    {i j x x' : V} (hi : i ∈ S.N) (hj : j ∈ S.N) (hns : ¬ S.SameClass i j)
    (hx : x ∈ S.U) (hadj : S.B.Adj i x) (ht : S.Touches x j)
    (hx' : x' ∈ S.U) (hadj' : S.B.Adj i x') (ht' : S.Touches x' j) : x = x' := by
  by_contra hne
  have hk := S.k_ge_two h6
  have h1 := S.p_eq_of_nbr hP hH h6 hu hi hj hns hx hadj ht (Or.inl rfl)
  have h2 := S.p_eq_of_nbr hP hH h6 hu hi hj hns hx' hadj' ht' (Or.inl rfl)
  have h3 := S.p_add_le_c hH hj hx hadj hx' hadj' hne
  rw [h1, h2, S.c_diff' hP hH h6 hu hi hj hns] at h3
  have : 0 < 1 / (8 - (S.d : ℚ)) := one_div_pos.2 (by linarith)
  linarith

/-- Part of (5.5): only one component touches two given elements of different classes. -/
theorem reach_of_common (hP : S.PotFacts) (hH : S.HarmFacts) (h6 : S.d ≤ 6)
    (hu : S.UnitMatching) {i j x y : V} (hi : i ∈ S.N) (hj : j ∈ S.N)
    (hns : ¬ S.SameClass i j) (hx : x ∈ S.U) (hy : y ∈ S.U) (hxi : S.Touches x i)
    (hxj : S.Touches x j) (hyi : S.Touches y i) (hyj : S.Touches y j) :
    S.IG.Reachable x y := by
  obtain ⟨x', hx', hadj⟩ := hxi
  obtain ⟨y', hy', hadj'⟩ := hyi
  have := S.nbr_unique' hP hH h6 hu hi hj hns (S.mem_U_of_reach hx hx') hadj.symm
    (S.touches_of_reach hx' hxj) (S.mem_U_of_reach hy hy') hadj'.symm
    (S.touches_of_reach hy' hyj)
  rw [this] at hx'
  exact hx'.trans hy'.symm

theorem exists_other_class (hP : S.PotFacts) (hs : S.Std) {i : V} (hi : i ∈ S.N) :
    ∃ j ∈ S.N, ¬ S.SameClass i j := by
  have h3 : (3 : ℚ) ≤ S.d := by exact_mod_cast hs.d_ge
  by_cases hp : ∃ i', S.Matched i i'
  · obtain ⟨i', hm⟩ := hp
    have hc := S.card_erase_erase hi hm.2.1 hm.2.2.1
    have hne : ((S.N.erase i).erase i').Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℚ) < ((S.N.erase i).erase i').card := by rw [hc]; linarith
      exact_mod_cast this
    obtain ⟨j, hj⟩ := hne
    have hj1 := Finset.mem_erase.1 hj
    have hj2 := Finset.mem_erase.1 hj1.2
    refine ⟨j, hj2.2, ?_⟩
    rintro (h | h)
    · exact hj2.1 h.symm
    · exact hj1.1 (S.matched_unique hP hs.unit h hm)
  · have : 1 < S.N.card := by
      rw [S.card_N]
      have := hs.d_ge
      omega
    obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne this i
    refine ⟨j, hj, ?_⟩
    rintro (h | h)
    · exact hji h.symm
    · exact hp ⟨j, h⟩

/-- A component touching every boundary vertex is the crossing component. -/
theorem isCross_of_touches_all (hP : S.PotFacts) (hH : S.HarmFacts) (hs : S.Std) {t : V}
    (ht : t ∈ S.U) (hall : ∀ i ∈ S.N, S.Touches t i) : S.IsCross t := by
  have h6 := hs.d_le
  have hu := hs.unit
  have huniq : ∀ x ∈ S.U, ∀ i ∈ S.N, ∀ j ∈ S.N, ¬ S.SameClass i j →
      S.Touches x i → S.Touches x j → S.IG.Reachable t x :=
    fun x hx i hi j hj hns hxi hxj =>
      S.reach_of_common hP hH h6 hu hi hj hns ht hx (hall i hi) (hall j hj) hxi hxj
  refine ⟨ht, hall, huniq, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, hns⟩ := S.exists_other_class hP hs hi
    obtain ⟨z, hz, hadj, hzj⟩ := S.exists_nbr hP hH h6 hu hi hj hns
    have hr : S.IG.Reachable t z :=
      huniq z hz i hi j hj hns (S.touches_of_adj hadj.symm) hzj
    refine ⟨z, ⟨hadj, hr⟩, ?_⟩
    rintro y ⟨hy1, hy2⟩
    exact S.nbr_unique' hP hH h6 hu hi hj hns (S.mem_U_of_reach ht hy2) hy1
      (S.touches_of_reach hy2 (hall j hj)) hz hadj hzj
  · intro i hi x hadj hr j hj hns
    exact S.p_eq_of_nbr hP hH h6 hu hi hj hns (S.mem_U_of_reach ht hr) hadj
      (S.touches_of_reach hr (hall j hj)) (Or.inl rfl)
  · intro x hx hnr
    obtain ⟨a, ha, b, hb, hab, ta, tb⟩ := hP.touches_two x hx
    have hm : S.Matched a b := by
      by_contra hnm
      refine hnr (huniq x hx a ha b hb ?_ ta tb)
      rintro (h | h)
      · exact hab h
      · exact hnm h
    refine ⟨a, b, hm, fun l hl => ⟨fun tl => ?_, ?_⟩⟩
    · by_contra hne
      push Not at hne
      apply hnr
      refine huniq x hx a ha l hl ?_ ta tl
      rintro (h | h)
      · exact hne.1 h.symm
      · exact hne.2 (S.matched_unique hP hu h hm)
    · rintro (h | h)
      · rw [h]; exact ta
      · rw [h]; exact tb

/-- Proposition 5.4 (c) when there is a singleton. -/
theorem cross_single (hP : S.PotFacts) (hH : S.HarmFacts) (hs : S.Std) {i₀ : V}
    (hi₀ : i₀ ∈ S.N) (hno : ¬ ∃ j, S.Matched i₀ j) : ∃ t, S.IsCross t := by
  have h6 := hs.d_le
  have hu := hs.unit
  have hk := S.k_ge_two h6
  have hk0 : (8 - (S.d : ℚ)) ≠ 0 := by linarith
  obtain ⟨j₀, hj₀, hns₀⟩ := S.exists_other_class hP hs hi₀
  have hns₀' : ¬ S.SameClass j₀ i₀ := fun h => hns₀ (S.sameClass_symm hP h)
  obtain ⟨t, ht, hadjt, htj⟩ := S.exists_nbr hP hH h6 hu hi₀ hj₀ hns₀
  have hti : S.Touches t i₀ := S.touches_of_adj hadjt.symm
  obtain ⟨x', hx', hadjx, hxi⟩ := S.exists_nbr hP hH h6 hu hj₀ hi₀ hns₀'
  have hxj : S.Touches x' j₀ := S.touches_of_adj hadjx.symm
  have htx : S.IG.Reachable t x' :=
    S.reach_of_common hP hH h6 hu hi₀ hj₀ hns₀ ht hx' hti htj hxi hxj
  have hpx : S.p x' i₀ = 1 / (8 - (S.d : ℚ)) :=
    S.p_eq_of_nbr hP hH h6 hu hj₀ hi₀ hns₀' hx' hadjx hxi (Or.inl rfl)
  refine ⟨t, S.isCross_of_touches_all hP hH hs ht ?_⟩
  intro l hl
  by_cases hli : l = i₀
  · rw [hli]; exact hti
  have hnsl : ¬ S.SameClass i₀ l := by
    rintro (h | h)
    · exact hli h.symm
    · exact hno ⟨l, h⟩
  obtain ⟨y, hy, hadjy, hyl⟩ := S.exists_nbr hP hH h6 hu hi₀ hl hnsl
  have hyi : S.Touches y i₀ := S.touches_of_adj hadjy.symm
  by_contra hntl
  have hnr : ¬ S.IG.Reachable x' y := fun h =>
    hntl (S.touches_of_reach (htx.trans h).symm hyl)
  have hmix := hH.mixed x' hx' y hy hnr
  have hzero : ∀ a ∈ S.N, ∀ b ∈ S.N, (a ≠ i₀ ∨ b ≠ i₀) →
      S.p x' a * ((S.M a b : ℚ) - 1) * S.p y b = 0 := by
    intro a ha b hb hab
    by_contra hne
    have h1 : S.p x' a ≠ 0 := fun h => hne (by rw [h]; ring)
    have h2 : S.p y b ≠ 0 := fun h => hne (by rw [h]; ring)
    have h3 : S.M a b ≠ 1 := fun h => hne (by rw [h]; push_cast; ring)
    have ta := S.touches_of_p_ne_zero hH hx' ha h1
    have tb := S.touches_of_p_ne_zero hH hy hb h2
    have hsc : a = b ∨ S.Matched a b := by
      by_cases hab' : a = b
      · exact Or.inl hab'
      · right
        by_contra hnm
        exact h3 (S.M_eq_one hP hu ha hb hab' hnm)
    have hb0 : b ≠ i₀ := by
      intro hb0
      rcases hsc with h | h
      · exact hab.elim (fun h' => h' (h.trans hb0)) (fun h' => h' hb0)
      · rw [hb0] at h
        exact hno ⟨a, S.matched_symm hP h⟩
    have tb' : S.Touches x' b := by
      rcases hsc with h | h
      · rw [← h]; exact ta
      · exact S.touch_pair' hP hH hu hx' h ta
    have hnsb : ¬ S.SameClass i₀ b := by
      rintro (h | h)
      · exact hb0 h.symm
      · exact hno ⟨b, h⟩
    exact hnr (S.reach_of_common hP hH h6 hu hi₀ hb hnsb hx' hy hxi tb' hyi tb)
  have hsum : ∑ a ∈ S.N, ∑ b ∈ S.N, S.p x' a * (S.M a b : ℚ) * S.p y b = 1 + S.p y i₀ := by
    have hsplit : ∀ a b, S.p x' a * (S.M a b : ℚ) * S.p y b
        = S.p x' a * S.p y b + S.p x' a * ((S.M a b : ℚ) - 1) * S.p y b := fun a b => by ring
    simp only [hsplit, Finset.sum_add_distrib]
    have e1 : ∑ a ∈ S.N, ∑ b ∈ S.N, S.p x' a * S.p y b = 1 := by
      rw [← Finset.sum_mul_sum, hH.p_sum x' hx', hH.p_sum y hy]
      norm_num
    have e2 : ∑ a ∈ S.N, ∑ b ∈ S.N, S.p x' a * ((S.M a b : ℚ) - 1) * S.p y b
        = S.p y i₀ := by
      rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
      · rw [hpx, S.M_diag' hP hu hi₀, ite_eq_right hno,
          show (((9 - (S.d : ℤ) : ℤ) : ℚ)) - 1 = 8 - (S.d : ℚ) by push_cast; ring,
          one_div, inv_mul_cancel₀ hk0, one_mul]
      · intro b hb hne
        exact hzero i₀ hi₀ b hb (Or.inr hne)
      · intro h
        exact absurd hi₀ h
      · intro a ha hne
        exact Finset.sum_eq_zero fun b hb => hzero a ha b hb (Or.inl hne)
      · intro h
        exact absurd hi₀ h
    rw [e1, e2]
  rw [hsum] at hmix
  exact not_int_between _ _ hmix.symm (S.p_pos_of_touches hH hy hi₀ hyi)
    (S.p_lt_one hP hH hy hi₀)

/-- Proposition 5.4 (c) when there is no singleton. -/
theorem cross_all_matched (hP : S.PotFacts) (hH : S.HarmFacts) (hs : S.Std)
    (hall : ∀ i ∈ S.N, ∃ j, S.Matched i j) : ∃ t, S.IsCross t := by
  have h6 := hs.d_le
  have hu := hs.unit
  have hne : S.N.Nonempty := by
    rw [← Finset.card_pos, S.card_N]
    have := hs.d_ge
    omega
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨i₁, hm₀⟩ := hall i₀ hi₀
  obtain ⟨j₀, hj₀, hns₀⟩ := S.exists_other_class hP hs hi₀
  obtain ⟨j₁, hm₁⟩ := hall j₀ hj₀
  have hd4 : S.d ≤ 4 := by
    have h5 := S.d_le_five_of_matched hP hu h6 hm₀
    by_contra hcon
    exact hs.no5 (by omega) i₀ i₁ hm₀
  obtain ⟨t, ht, hadjt, htj⟩ := S.exists_nbr hP hH h6 hu hi₀ hj₀ hns₀
  have hti : S.Touches t i₀ := S.touches_of_adj hadjt.symm
  have hti₁ := S.touch_pair' hP hH hu ht hm₀ hti
  have htj₁ := S.touch_pair' hP hH hu ht hm₁ htj
  refine ⟨t, S.isCross_of_touches_all hP hH hs ht ?_⟩
  intro l hl
  by_contra hntl
  have l1 : l ≠ i₀ := fun h => hntl (h ▸ hti)
  have l2 : l ≠ i₁ := fun h => hntl (h ▸ hti₁)
  have l3 : l ≠ j₀ := fun h => hntl (h ▸ htj)
  have l4 : l ≠ j₁ := fun h => hntl (h ▸ htj₁)
  have a1 : i₀ ≠ i₁ := hm₀.2.2.1
  have a2 : i₀ ≠ j₀ := fun h => hns₀ (Or.inl h)
  have a3 : i₀ ≠ j₁ := by
    intro h
    rw [← h] at hm₁
    exact hns₀ (Or.inr (S.matched_symm hP hm₁))
  have a4 : i₁ ≠ j₀ := by
    intro h
    rw [h] at hm₀
    exact hns₀ (Or.inr hm₀)
  have a5 : i₁ ≠ j₁ := by
    intro h
    rw [← h] at hm₁
    exact a2 (S.matched_unique hP hu (S.matched_symm hP hm₁) (S.matched_symm hP hm₀)).symm
  have a6 : j₀ ≠ j₁ := hm₁.2.2.1
  have hsub : ({l, i₀, i₁, j₀, j₁} : Finset V) ⊆ S.N := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h | h | h <;> rw [h]
    exacts [hl, hi₀, hm₀.2.1, hj₀, hm₁.2.1]
  have hcard : ({l, i₀, i₁, j₀, j₁} : Finset V).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [l1, l2, l3, l4]),
      Finset.card_insert_of_notMem (by simp [a1, a2, a3]),
      Finset.card_insert_of_notMem (by simp [a4, a5]), Finset.card_pair a6]
  have := Finset.card_le_card hsub
  rw [hcard, S.card_N] at this
  omega

/-- Proposition 5.4 (c). -/
theorem cross' (hP : S.PotFacts) (hH : S.HarmFacts) (hs : S.Std) : ∃ t, S.IsCross t := by
  by_cases h : ∀ i ∈ S.N, ∃ j, S.Matched i j
  · exact S.cross_all_matched hP hH hs h
  · push Not at h
    obtain ⟨i₀, hi₀, hno⟩ := h
    exact S.cross_single hP hH hs hi₀ (by push Not; exact hno)

/-- Proposition 5.4 (e). -/
theorem d_le_four' (hP : S.PotFacts) (hH : S.HarmFacts) (hs : S.Std) {t : V}
    (ht : S.IsCross t) : S.d ≤ 4 := by
  have hsum := hP.f_sum t (S.mem_U.1 ht.mem).1
  have hge : ∑ _j ∈ S.N, (2 : ℤ) ≤ ∑ j ∈ S.N, S.f j t :=
    Finset.sum_le_sum fun j hj =>
      S.f_ge_two' hP hH hs.d_le hs.unit ht.mem hj (ht.touches_all j hj)
  rw [Finset.sum_const, nsmul_eq_mul, S.card_N, hsum] at hge
  omega

/-- Equations (5.3), (5.4) and Proposition 5.4. -/
theorem sec5Facts (hP : S.PotFacts) (hH : S.HarmFacts) (hs : S.Std) : S.Sec5Facts := by
  have h6 := hs.d_le
  have hu := hs.unit
  obtain ⟨t, ht⟩ := S.cross' hP hH hs
  exact
    { M_off := fun i hi j hj hij => S.M_off' hP hu hi hj hij
      M_diag := fun i hi => S.M_diag' hP hu hi
      c_diff := fun i hi j hj hns => S.c_diff' hP hH h6 hu hi hj hns
      c_matched := fun i j hm => S.c_matched' hP hH h6 hu hm
      f_eq := fun x hx j hj => S.f_eq' hH hx hj
      touch_pair := fun x hx i j hm ht => S.touch_pair' hP hH hu hx hm ht
      f_ge_two := fun x hx j hj ht => S.f_ge_two' hP hH h6 hu hx hj ht
      cross := ⟨t, ht⟩
      nonadj := fun i hi j hj hns => S.nonadj' hP hH h6 hu hi hj hns
      d_le_four := S.d_le_four' hP hH hs ht }

end Setup

end Jac8
