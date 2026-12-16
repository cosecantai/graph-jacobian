/-
  Lemma 6.1: the local structure at a vertex of maximum degree four.
-/
import Jac8.Harmonic

open Classical

namespace Jac8

variable {V : Type*} [Fintype V]

namespace Setup

variable (S : Setup V)

/-! ### Matched pairs -/

theorem d4_matched_symm (hP : S.PotFacts) {i j : V} (h : S.Matched i j) : S.Matched j i := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, ?_⟩
  have h2 : S.f j i = 2 := h.2.2.2
  show S.f i j = 2
  rw [hP.f_symm i j]
  exact h2

theorem d4_w_nonneg (h5 : S.Sec5Facts) {i l : V} (hi : i ∈ S.N) (hl : l ∈ S.N.erase i) :
    0 ≤ S.M i l - 1 := by
  have := h5.M_off i hi l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl).symm
  split_ifs at this <;> omega

theorem d4_partner_unique (hs : S.Std) (h5 : S.Sec5Facts) {i j j' : V} (h : S.Matched i j)
    (h' : S.Matched i j') : j = j' := by
  by_contra hne
  have hu := hs.unit i h.1
  have hj : j ∈ S.N.erase i := Finset.mem_erase.mpr ⟨h.2.2.1.symm, h.2.1⟩
  have hj' : j' ∈ (S.N.erase i).erase j :=
    Finset.mem_erase.mpr ⟨fun e => hne e.symm, Finset.mem_erase.mpr ⟨h'.2.2.1.symm, h'.2.1⟩⟩
  rw [← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ _ hj'] at hu
  have h0 : 0 ≤ ∑ x ∈ ((S.N.erase i).erase j).erase j', (S.M i x - 1) :=
    Finset.sum_nonneg fun x hx =>
      S.d4_w_nonneg h5 h.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
  have h1 := h.2.2.2
  have h2 := h'.2.2.2
  omega

/-! ### The potentials at interior vertices, `d = 4` -/

theorem d4_f_single (hP : S.PotFacts) (h5 : S.Sec5Facts) (hd : S.d = 4) {x j : V} (hx : x ∈ S.U)
    (hj : j ∈ S.N) (hn : ¬ ∃ l, S.Matched j l) : (S.f j x : ℚ) = 1 + 4 * S.p x j := by
  rw [h5.f_eq x hx j hj, Finset.sum_eq_single j]
  · have h1 := h5.M_diag j hj
    rw [if_neg hn, hd] at h1
    rw [h1]
    push_cast
    ring
  · intro i hi hij
    have h1 := h5.M_off i hi j hj hij
    rw [if_neg (fun h => hn ⟨i, S.d4_matched_symm hP h⟩)] at h1
    rw [h1]
    simp
  · intro h
    exact absurd hj h

theorem d4_f_pair (hP : S.PotFacts) (hs : S.Std) (h5 : S.Sec5Facts) (hd : S.d = 4) {x j j' : V}
    (hx : x ∈ S.U) (hm : S.Matched j j') : (S.f j x : ℚ) = 1 + 3 * S.p x j + S.p x j' := by
  rw [h5.f_eq x hx j hm.1, Finset.sum_eq_add_of_mem j j' hm.1 hm.2.1 hm.2.2.1]
  · have h1 := h5.M_diag j hm.1
    rw [if_pos ⟨j', hm⟩, hd] at h1
    have h2 : S.M j' j = 2 := (S.d4_matched_symm hP hm).2.2.2
    rw [h1, h2]
    push_cast
    ring
  · rintro i hi ⟨hij, hij'⟩
    have h1 := h5.M_off i hi j hm.1 hij
    rw [if_neg (fun h => hij' (S.d4_partner_unique hs h5 (S.d4_matched_symm hP h) hm))] at h1
    rw [h1]
    simp

/-! ### The crossing component -/

theorem d4_cross_touches {t x i : V} (hT : S.IsCross t) (hx : S.IG.Reachable t x) (hi : i ∈ S.N) :
    S.Touches x i := by
  obtain ⟨y, hy, hyi⟩ := hT.touches_all i hi
  exact ⟨y, hx.symm.trans hy, hyi⟩

theorem d4_card_N (hd : S.d = 4) : S.N.card = 4 := hd

theorem d4_cross_f (hP : S.PotFacts) (h5 : S.Sec5Facts) (hd : S.d = 4) {t x : V} (hT : S.IsCross t)
    (hx : S.IG.Reachable t x) : ∀ j ∈ S.N, S.f j x = 2 := by
  have hxU := S.reach_mem_U hT.mem hx
  have hsum := hP.f_sum x (S.mem_U.mp hxU).1
  have hge : ∀ j ∈ S.N, 0 ≤ S.f j x - 2 := fun j hj => by
    have := h5.f_ge_two x hxU j hj (S.d4_cross_touches hT hx hj)
    omega
  have h0 : ∑ j ∈ S.N, (S.f j x - 2) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, S.d4_card_N hd]
    simp
  intro j hj
  have := (Finset.sum_eq_zero_iff_of_nonneg hge).mp h0 j hj
  omega

theorem d4_cross_p (hP : S.PotFacts) (hs : S.Std) (h5 : S.Sec5Facts) (hd : S.d = 4) {t x : V}
    (hT : S.IsCross t) (hx : S.IG.Reachable t x) : ∀ j ∈ S.N, S.p x j = 1 / 4 := by
  intro j hj
  have hxU := S.reach_mem_U hT.mem hx
  have hf := S.d4_cross_f hP h5 hd hT hx
  by_cases hn : ∃ l, S.Matched j l
  · obtain ⟨l, hm⟩ := hn
    have h1 := S.d4_f_pair hP hs h5 hd hxU hm
    have h2 := S.d4_f_pair hP hs h5 hd hxU (S.d4_matched_symm hP hm)
    rw [hf j hj] at h1
    rw [hf l hm.2.1] at h2
    push_cast at h1 h2
    linarith
  · have h1 := S.d4_f_single hP h5 hd hxU hj hn
    rw [hf j hj] at h1
    push_cast at h1
    linarith

theorem d4_cross_nbrs (hP : S.PotFacts) (hH : S.HarmFacts) (hs : S.Std) (h5 : S.Sec5Facts)
    (hd : S.d = 4) {t x i₀ : V} (hT : S.IsCross t) (hx : S.IG.Reachable t x) (hi₀ : i₀ ∈ S.N)
    (hadj : S.B.Adj x i₀) : nbrs S.B x = S.N := by
  have hxU := S.reach_mem_U hT.mem hx
  have hall : ∀ j ∈ S.N, S.B.Adj x j := by
    intro j hj
    by_contra hnj
    have hharm := hH.p_isHarm.2 x hxU j hj
    have hle : ∀ z ∈ nbrs S.B x, S.p z j ≤ S.p x j := by
      intro z hz
      rw [mem_nbrs] at hz
      rw [S.d4_cross_p hP hs h5 hd hT hx j hj]
      rcases S.nbr_of_U hxU hz with hzN | hzU
      · rw [hH.p_isHarm.1 z hzN j hj, if_neg (by rintro rfl; exact hnj hz)]
        norm_num
      · rw [S.d4_cross_p hP hs h5 hd hT
          (hx.trans (SimpleGraph.Adj.reachable (G := S.IG) ⟨hz, hxU, hzU⟩)) j hj]
    have h1 := harm_nbr_eq S.B (fun z => S.p z j) x hharm hle i₀ (mem_nbrs.mpr hadj)
    beta_reduce at h1
    rw [hH.p_isHarm.1 i₀ hi₀ j hj, if_neg (by rintro rfl; exact hnj hadj),
      S.d4_cross_p hP hs h5 hd hT hx j hj] at h1
    norm_num at h1
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    exact mem_nbrs.mpr (hall j hj)
  · exact S.hmax x

theorem d4_cross_single {x y : V} (hnb : nbrs S.B x = S.N) (hy : S.IG.Reachable x y) : y = x := by
  obtain ⟨p⟩ := hy
  cases p with
  | nil => rfl
  | cons h p =>
    exfalso
    have h1 := mem_nbrs.mpr h.1
    rw [hnb] at h1
    exact S.not_mem_U_of_mem_N h1 h.2.2

/-- The standing facts of Section 6, with `T = {t}`, `t = v'`. -/
structure D4 (t : V) : Prop where
  hP : S.PotFacts
  hH : S.HarmFacts
  hs : S.Std
  h5 : S.Sec5Facts
  hd : S.d = 4
  hT : S.IsCross t
  nb : nbrs S.B t = S.N
  single : ∀ x, S.IG.Reachable t x → x = t

theorem exists_D4 (hP : S.PotFacts) (hH : S.HarmFacts) (hs : S.Std) (h5 : S.Sec5Facts)
    (hd : S.d = 4) : ∃ t, S.D4 t := by
  obtain ⟨t, hT⟩ := h5.cross
  have hne : S.N.Nonempty := by
    rw [← Finset.card_pos, S.d4_card_N hd]
    norm_num
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨y, hy, hyi⟩ := hT.touches_all i₀ hi₀
  have hnb := S.d4_cross_nbrs hP hH hs h5 hd hT hy hi₀ hyi
  have hty : t = y := S.d4_cross_single hnb hy.symm
  subst hty
  exact ⟨t, hP, hH, hs, h5, hd, hT, hnb, fun x hx => S.d4_cross_single hnb hx⟩

end Setup

namespace Setup.D4

variable {S : Setup V} {t : V}

theorem adj_t (D : S.D4 t) {i : V} (hi : i ∈ S.N) : S.B.Adj i t := by
  have h : i ∈ nbrs S.B t := by rw [D.nb]; exact hi
  exact (mem_nbrs.mp h).symm

theorem p_t (D : S.D4 t) {j : V} (hj : j ∈ S.N) : S.p t j = 1 / 4 :=
  S.d4_cross_p D.hP D.hs D.h5 D.hd D.hT (SimpleGraph.Reachable.refl t) j hj

/-- A component other than `T` that touches `i` touches exactly a matched pair `{i, j}`. -/
theorem other (D : S.D4 t) {z i : V} (hz : z ∈ S.U) (hzt : z ≠ t) (hi : i ∈ S.N)
    (hti : S.Touches z i) :
    ∃ j, S.Matched i j ∧ ∀ l ∈ S.N, (S.Touches z l ↔ l = i ∨ l = j) := by
  obtain ⟨a, b, hab, h⟩ := D.hT.other z hz (fun hr => hzt (D.single z hr))
  rcases (h i hi).mp hti with e | e
  · subst e
    exact ⟨b, hab, h⟩
  · subst e
    exact ⟨a, S.d4_matched_symm D.hP hab, fun l hl => by rw [h l hl]; exact or_comm⟩

theorem half (D : S.D4 t) {z i j : V} (hz : z ∈ S.U) (hzt : z ≠ t) (hm : S.Matched i j)
    (hti : S.Touches z i) :
    S.p z i = 1 / 2 ∧ S.p z j = 1 / 2 ∧ ∀ l ∈ S.N, (S.Touches z l ↔ l = i ∨ l = j) := by
  obtain ⟨j', hm', h⟩ := D.other hz hzt hm.1 hti
  obtain rfl := S.d4_partner_unique D.hs D.h5 hm hm'
  have hpi : 0 < S.p z i := (D.hH.p_pos_iff z hz i hm.1).mpr hti
  have hpj : 0 < S.p z j :=
    (D.hH.p_pos_iff z hz j hm.2.1).mpr ((h j hm.2.1).mpr (Or.inr rfl))
  have hsum : S.p z i + S.p z j = 1 := by
    rw [← D.hH.p_sum z hz, Finset.sum_eq_add_of_mem i j hm.1 hm.2.1 hm.2.2.1]
    rintro l hl ⟨hli, hlj⟩
    have h0 := D.hH.p_nonneg z hz l hl
    by_contra hne
    have hpos : 0 < S.p z l := lt_of_le_of_ne h0 (Ne.symm hne)
    rcases (h l hl).mp ((D.hH.p_pos_iff z hz l hl).mp hpos) with e | e
    exacts [hli e, hlj e]
  have hf := S.d4_f_pair D.hP D.hs D.h5 D.hd hz hm
  have h3 : S.f i z = 3 := by
    have h1 : ((2 : ℤ) : ℚ) < S.f i z := by rw [hf]; push_cast; linarith
    have h2 : (S.f i z : ℚ) < ((4 : ℤ) : ℚ) := by rw [hf]; push_cast; linarith
    have h1' : (2 : ℤ) < S.f i z := by exact_mod_cast h1
    have h2' : S.f i z < 4 := by exact_mod_cast h2
    omega
  rw [h3] at hf
  push_cast at hf
  exact ⟨by linarith, by linarith, h⟩

theorem adj_both (D : S.D4 t) {z i j : V} (hz : z ∈ S.U) (hzt : z ≠ t) (hm : S.Matched i j)
    (hadj : S.B.Adj z i) : S.B.Adj z j := by
  have hti : S.Touches z i := ⟨z, SimpleGraph.Reachable.refl _, hadj⟩
  obtain ⟨hpi, hpj, h⟩ := D.half hz hzt hm hti
  by_contra hnj
  have hharm := D.hH.p_isHarm.2 z hz j hm.2.1
  have hle : ∀ y ∈ nbrs S.B z, S.p y j ≤ S.p z j := by
    intro y hy
    rw [mem_nbrs] at hy
    rw [hpj]
    rcases S.nbr_of_U hz hy with hyN | hyU
    · rw [D.hH.p_isHarm.1 y hyN j hm.2.1, if_neg (by rintro rfl; exact hnj hy)]
      norm_num
    · have hr : S.IG.Reachable y z := SimpleGraph.Adj.reachable (G := S.IG) ⟨hy.symm, hyU, hz⟩
      have hyt : y ≠ t := by
        rintro rfl
        exact hzt (D.single z hr)
      rw [(D.half hyU hyt hm ⟨z, hr, hadj⟩).2.1]
  have h1 := harm_nbr_eq S.B (fun y => S.p y j) z hharm hle i (mem_nbrs.mpr hadj)
  beta_reduce at h1
  rw [D.hH.p_isHarm.1 i hm.1 j hm.2.1, if_neg hm.2.2.1, hpj] at h1
  norm_num at h1

/-- The interior neighbours of `i` other than `v'`. -/
noncomputable def A (S : Setup V) (t i : V) : Finset V :=
  ((nbrs S.B i).filter (· ∈ S.U)).erase t

theorem mem_A {i z : V} : z ∈ A S t i ↔ z ≠ t ∧ S.B.Adj i z ∧ z ∈ S.U := by
  simp [A]

theorem A_sub (D : S.D4 t) {i j : V} (hm : S.Matched i j) : A S t i ⊆ A S t j := by
  intro z hz
  rw [mem_A] at hz ⊢
  exact ⟨hz.1, (D.adj_both hz.2.2 hz.1 hm hz.2.1.symm).symm, hz.2.2⟩

theorem A_eq (D : S.D4 t) {i j : V} (hm : S.Matched i j) : A S t j = A S t i :=
  Finset.Subset.antisymm (D.A_sub (S.d4_matched_symm D.hP hm)) (D.A_sub hm)

theorem c_eq (D : S.D4 t) {i j : V} (hm : S.Matched i j) :
    (if S.B.Adj i j then (1 : ℚ) else 0) + 1 / 4 + ((A S t i).card : ℚ) / 2 = 5 / 4 := by
  have hc := D.h5.c_matched i j hm
  rw [D.hd] at hc
  unfold Setup.c at hc
  have htm : t ∈ (nbrs S.B i).filter (· ∈ S.U) := by
    rw [Finset.mem_filter, mem_nbrs]
    exact ⟨D.adj_t hm.1, D.hT.mem⟩
  rw [← Finset.add_sum_erase _ _ htm] at hc
  have hrest : ∑ x ∈ ((nbrs S.B i).filter (· ∈ S.U)).erase t, S.p x j
      = ((A S t i).card : ℚ) * (1 / 2) := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 / 2 : ℚ)), Finset.sum_const, nsmul_eq_mul]
    · rfl
    · intro x hx
      have hx' : x ∈ A S t i := hx
      rw [mem_A] at hx'
      exact (D.half hx'.2.2 hx'.1 hm ⟨x, SimpleGraph.Reachable.refl _, hx'.2.1.symm⟩).2.1
  rw [hrest, D.p_t hm.2.1] at hc
  norm_num at hc ⊢
  linarith

theorem nbr_N (D : S.D4 t) {i z : V} (hi : i ∈ S.N) (h : S.B.Adj i z) :
    z = S.v ∨ (z ∈ S.N ∧ S.Matched i z) ∨ z = t ∨ (z ∈ S.U ∧ z ≠ t) := by
  by_cases hzv : z = S.v
  · exact Or.inl hzv
  by_cases hzN : z ∈ S.N
  · right; left
    refine ⟨hzN, ?_⟩
    have hsc : S.SameClass i z := by
      by_contra hns
      exact D.h5.nonadj i hi z hzN hns h
    rcases hsc with e | hm
    · exact absurd h (e ▸ S.B.loopless.irrefl i)
    · exact hm
  by_cases hzt : z = t
  · exact Or.inr (Or.inr (Or.inl hzt))
  · exact Or.inr (Or.inr (Or.inr ⟨S.mem_U.mpr ⟨hzv, fun h' => hzN (S.mem_N.mpr h')⟩, hzt⟩))

theorem nbrs_matched (D : S.D4 t) {i j : V} (hm : S.Matched i j) (z : V) :
    z ∈ nbrs S.B i ↔ z = S.v ∨ z = t ∨ (z = j ∧ S.B.Adj i j) ∨ z ∈ A S t i := by
  rw [mem_nbrs]
  constructor
  · intro h
    rcases D.nbr_N hm.1 h with h1 | ⟨_, h2⟩ | h3 | ⟨h4, h5⟩
    · exact Or.inl h1
    · obtain rfl := S.d4_partner_unique D.hs D.h5 hm h2
      exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inr (mem_A.mpr ⟨h5, h, h4⟩)))
  · rintro (rfl | rfl | ⟨rfl, h⟩ | h)
    · exact (S.mem_N.mp hm.1).symm
    · exact D.adj_t hm.1
    · exact h
    · exact (mem_A.mp h).2.1

theorem side_matched (D : S.D4 t) {i j : V} (hm : S.Matched i j) : SideType S.B S.v t i j := by
  have hm' := S.d4_matched_symm D.hP hm
  have hc := D.c_eq hm
  have hA := D.A_eq hm
  have hi := D.nbrs_matched hm
  have hj := D.nbrs_matched hm'
  rw [hA] at hj
  by_cases hadj : S.B.Adj i j
  · right; left
    have h0 : A S t i = ∅ := by
      rw [if_pos hadj] at hc
      have h1 : ((A S t i).card : ℚ) = 0 := by linarith
      exact Finset.card_eq_zero.mp (by exact_mod_cast h1)
    constructor
    · ext z
      rw [hi z, h0]
      simp [hadj]
    · ext z
      rw [hj z, h0]
      simp [hadj.symm]
  · right; right
    have h2 : (A S t i).card = 2 := by
      rw [if_neg hadj] at hc
      have h1 : ((A S t i).card : ℚ) = 2 := by linarith
      exact_mod_cast h1
    obtain ⟨y, y', hyy', hE⟩ := Finset.card_eq_two.mp h2
    have hy : y ∈ A S t i := by rw [hE]; simp
    have hy' : y' ∈ A S t i := by rw [hE]; simp
    rw [mem_A, Setup.mem_U] at hy hy'
    refine ⟨y, y', hyy', hy.2.2.1, hy.1, hy'.2.2.1, hy'.1, hy.2.2.2, hy'.2.2.2, ?_, ?_⟩
    · ext z
      rw [hi z, hE]
      simp [hadj]
    · ext z
      have hadj' : ¬ S.B.Adj j i := fun h => hadj h.symm
      rw [hj z, hE]
      simp [hadj']

theorem nbrs_single (D : S.D4 t) {i : V} (hi : i ∈ S.N) (hn : ¬ ∃ l, S.Matched i l) :
    nbrs S.B i = {S.v, t} := by
  ext z
  simp only [mem_nbrs, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rcases D.nbr_N hi h with h1 | ⟨_, h2⟩ | h3 | ⟨h4, h5⟩
    · exact Or.inl h1
    · exact absurd ⟨z, h2⟩ hn
    · exact Or.inr h3
    · obtain ⟨j, hj, _⟩ := D.other h4 h5 hi ⟨z, SimpleGraph.Reachable.refl _, h.symm⟩
      exact absurd ⟨j, hj⟩ hn
  · rintro (rfl | rfl)
    · exact (S.mem_N.mp hi).symm
    · exact D.adj_t hi

/-! ### Sides -/

/-- `{i, j}` is a matched pair or a pair of singletons. -/
def IsSide (S : Setup V) (i j : V) : Prop :=
  i ∈ S.N ∧ j ∈ S.N ∧ i ≠ j ∧
    (S.Matched i j ∨ ((¬ ∃ l, S.Matched i l) ∧ ¬ ∃ l, S.Matched j l))

theorem IsSide.symm (D : S.D4 t) {i j : V} (h : IsSide S i j) : IsSide S j i :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.elim (fun hm => Or.inl (S.d4_matched_symm D.hP hm))
    (fun hn => Or.inr ⟨hn.2, hn.1⟩)⟩

theorem IsSide.partner (D : S.D4 t) {i j l : V} (h : IsSide S i j) (hl : S.Matched i l) :
    l = j := by
  rcases h.2.2.2 with hm | hn
  · exact S.d4_partner_unique D.hs D.h5 hl hm
  · exact absurd ⟨l, hl⟩ hn.1

theorem sideType (D : S.D4 t) {i j : V} (h : IsSide S i j) : SideType S.B S.v t i j := by
  rcases h.2.2.2 with hm | hn
  · exact D.side_matched hm
  · exact Or.inl ⟨D.nbrs_single h.1 hn.1, D.nbrs_single h.2.1 hn.2⟩

theorem exists_sides (D : S.D4 t) : ∃ a b c d : V, a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧
    b ≠ d ∧ S.N = {a, b, c, d} ∧ IsSide S a b ∧ IsSide S c d := by
  have hN := S.d4_card_N D.hd
  by_cases hex : ∃ x y, S.Matched x y
  · obtain ⟨x, y, hm⟩ := hex
    have hm' := S.d4_matched_symm D.hP hm
    have hy : y ∈ S.N.erase x := Finset.mem_erase.mpr ⟨hm.2.2.1.symm, hm.2.1⟩
    have hcard : ((S.N.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hm.1, hN]
    obtain ⟨c, d, hcd, hE⟩ := Finset.card_eq_two.mp hcard
    have hmem : ∀ z, z ∈ (S.N.erase x).erase y ↔ z = c ∨ z = d := by
      intro z; rw [hE]; simp
    have hc := (hmem c).mpr (Or.inl rfl)
    have hd := (hmem d).mpr (Or.inr rfl)
    simp only [Finset.mem_erase] at hc hd hmem
    have hNeq : ∀ z, z ∈ S.N ↔ z = x ∨ z = y ∨ z = c ∨ z = d := by
      intro z
      constructor
      · intro hz
        by_cases hzx : z = x
        · exact Or.inl hzx
        by_cases hzy : z = y
        · exact Or.inr (Or.inl hzy)
        · exact Or.inr (Or.inr ((hmem z).mp ⟨hzy, hzx, hz⟩))
      · rintro (rfl | rfl | rfl | rfl)
        exacts [hm.1, hm.2.1, hc.2.2, hd.2.2]
    refine ⟨x, y, c, d, hm.2.2.1, hcd, fun e => hc.2.1 e.symm, fun e => hd.2.1 e.symm,
      fun e => hc.1 e.symm, fun e => hd.1 e.symm, ?_, ⟨hm.1, hm.2.1, hm.2.2.1, Or.inl hm⟩,
      ⟨hc.2.2, hd.2.2, hcd, ?_⟩⟩
    · ext z
      rw [hNeq z]
      simp
    · by_cases hmcd : S.Matched c d
      · exact Or.inl hmcd
      · right
        constructor
        · rintro ⟨l, hl⟩
          rcases (hNeq l).mp hl.2.1 with rfl | rfl | rfl | rfl
          · exact hc.1 (S.d4_partner_unique D.hs D.h5 (S.d4_matched_symm D.hP hl) hm)
          · exact hc.2.1 (S.d4_partner_unique D.hs D.h5 (S.d4_matched_symm D.hP hl) hm')
          · exact hl.2.2.1 rfl
          · exact hmcd hl
        · rintro ⟨l, hl⟩
          rcases (hNeq l).mp hl.2.1 with rfl | rfl | rfl | rfl
          · exact hd.1 (S.d4_partner_unique D.hs D.h5 (S.d4_matched_symm D.hP hl) hm)
          · exact hd.2.1 (S.d4_partner_unique D.hs D.h5 (S.d4_matched_symm D.hP hl) hm')
          · exact hmcd (S.d4_matched_symm D.hP hl)
          · exact hl.2.2.1 rfl
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hE⟩ := Finset.card_eq_four.mp hN
    have hno : ∀ z, ¬ ∃ l, S.Matched z l := fun z ⟨l, hl⟩ => hex ⟨z, l, hl⟩
    have hmem : ∀ z, z ∈ S.N ↔ z = a ∨ z = b ∨ z = c ∨ z = d := by
      intro z; rw [hE]; simp
    exact ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, hE,
      ⟨(hmem a).mpr (by simp), (hmem b).mpr (by simp), hab, Or.inr ⟨hno a, hno b⟩⟩,
      ⟨(hmem c).mpr (by simp), (hmem d).mpr (by simp), hcd, Or.inr ⟨hno c, hno d⟩⟩⟩

/-! ### Uniqueness of `v'` -/

theorem uniq (D : S.D4 t) {w : V} (hw : w ≠ S.v) (hn : nbrs S.B w = S.N) : w = t := by
  obtain ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, hE, hs1, hs2⟩ := D.exists_sides
  have hwU : w ∈ S.U := by
    rw [Setup.mem_U]
    refine ⟨hw, fun h => ?_⟩
    have h1 : w ∈ nbrs S.B w := by rw [hn]; exact S.mem_N.mpr h
    exact S.B.loopless.irrefl w (mem_nbrs.mp h1)
  have htouch : ∀ i ∈ S.N, S.Touches w i := fun i hi =>
    ⟨w, SimpleGraph.Reachable.refl _, mem_nbrs.mp (by rw [hn]; exact hi)⟩
  have hns : ¬ S.SameClass a c := by
    rintro (e | hm)
    · exact hac e
    · exact hbc (hs1.partner D hm).symm
  exact D.single w (D.hT.unique w hwU a hs1.1 c hs2.1 hns (htouch a hs1.1) (htouch c hs2.1))

/-! ### Separation -/

/-- The part of `B - {v, v'}` attached to the side `{i, j}`. -/
def InBlk (S : Setup V) (t i j z : V) : Prop :=
  z = i ∨ z = j ∨ (z ∈ S.U ∧ z ≠ t ∧ (S.Touches z i ∨ S.Touches z j))

theorem InBlk.swap {i j z : V} (h : InBlk S t i j z) : InBlk S t j i z := by
  rcases h with h | h | ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨h1, h2, h3.symm⟩)

theorem blk_step_N (D : S.D4 t) {i j z' : V} (hs : IsSide S i j) (h : S.B.Adj i z')
    (hv : z' ≠ S.v) (ht : z' ≠ t) : InBlk S t i j z' := by
  rcases D.nbr_N hs.1 h with h1 | ⟨_, h2⟩ | h3 | ⟨h4, h5⟩
  · exact absurd h1 hv
  · exact Or.inr (Or.inl (hs.partner D h2))
  · exact absurd h3 ht
  · exact Or.inr (Or.inr ⟨h4, h5, Or.inl ⟨z', SimpleGraph.Reachable.refl _, h.symm⟩⟩)

theorem blk_step_U (D : S.D4 t) {i j z z' : V} (hs : IsSide S i j) (hz : z ∈ S.U)
    (hzt : z ≠ t) (hti : S.Touches z i) (h : S.B.Adj z z') (hz'N : z' ∈ S.N) :
    z' = i ∨ z' = j := by
  obtain ⟨j', hm, hl⟩ := D.other hz hzt hs.1 hti
  obtain rfl := hs.partner D hm
  exact (hl z' hz'N).mp ⟨z, SimpleGraph.Reachable.refl _, h⟩

theorem blk_step (D : S.D4 t) {i j z z' : V} (hs : IsSide S i j) (hz : InBlk S t i j z)
    (h : S.B.Adj z z') (hv : z' ≠ S.v) (ht : z' ≠ t) : InBlk S t i j z' := by
  rcases hz with rfl | rfl | ⟨hzU, hzt, htch⟩
  · exact D.blk_step_N hs h hv ht
  · exact (D.blk_step_N (hs.symm D) h hv ht).swap
  · rcases S.nbr_of_U hzU h with hN | hU
    · rcases htch with hti | htj
      · rcases D.blk_step_U hs hzU hzt hti h hN with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · rcases D.blk_step_U (hs.symm D) hzU hzt htj h hN with e | e
        · exact Or.inr (Or.inl e)
        · exact Or.inl e
    · have hr : S.IG.Reachable z' z := SimpleGraph.Adj.reachable (G := S.IG) ⟨h.symm, hU, hzU⟩
      refine Or.inr (Or.inr ⟨hU, ht, ?_⟩)
      rcases htch with ⟨y, hy, hyi⟩ | ⟨y, hy, hyj⟩
      · exact Or.inl ⟨y, hr.trans hy, hyi⟩
      · exact Or.inr ⟨y, hr.trans hy, hyj⟩

theorem blk_walk (D : S.D4 t) {i j : V} (hs : IsSide S i j) :
    ∀ {a b : V} (p : S.B.Walk a b), InBlk S t i j a → S.v ∉ p.support → t ∉ p.support →
      InBlk S t i j b := by
  intro a b p
  induction p with
  | nil => intro h _ _; exact h
  | cons h p ih =>
    intro ha hv ht
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hv ht
    refine ih (D.blk_step hs ha h ?_ ?_) hv.2 ht.2
    · intro e
      exact hv.2 (e ▸ p.start_mem_support)
    · intro e
      exact ht.2 (e ▸ p.start_mem_support)

theorem separated (D : S.D4 t) {s₁ s₁' s₂ s₂' : V} (hs : IsSide S s₁ s₁')
    (h2 : s₂ ∈ S.N) (h2' : s₂' ∈ S.N) (h12 : s₁ ≠ s₂) (h12' : s₁ ≠ s₂')
    (h1'2 : s₁' ≠ s₂) (h1'2' : s₁' ≠ s₂') :
    ∀ a ∈ ({s₁, s₁'} : Finset V), ∀ b ∈ ({s₂, s₂'} : Finset V),
      ∀ p : S.B.Walk a b, S.v ∈ p.support ∨ t ∈ p.support := by
  intro a ha b hb p
  by_contra hcon
  rw [not_or] at hcon
  have ha' : InBlk S t s₁ s₁' a := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  have hb' := D.blk_walk hs p ha' hcon.1 hcon.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  have hbN : b ∈ S.N := by
    rcases hb with rfl | rfl
    exacts [h2, h2']
  rcases hb' with e | e | ⟨hU, _, _⟩
  · rcases hb with rfl | rfl
    exacts [h12 e.symm, h12' e.symm]
  · rcases hb with rfl | rfl
    exacts [h1'2 e.symm, h1'2' e.symm]
  · exact S.not_mem_U_of_mem_N hbN hU

end Setup.D4

/-- Lemma 6.1. -/
theorem Setup.local4 (S : Setup V) (hP : S.PotFacts) (hH : S.HarmFacts) (hs : S.Std)
    (h5 : S.Sec5Facts) (hd : S.d = 4) : Local4 S.B S.v := by
  obtain ⟨t, D⟩ := S.exists_D4 hP hH hs h5 hd
  obtain ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, hN, hs1, hs2⟩ := D.exists_sides
  exact ⟨t, a, b, c, d, (S.mem_U.mp D.hT.mem).1, D.nb,
    fun w hw hn => D.uniq hw hn, hab, hcd, hac, had, hbc, hbd, hN,
    D.sideType hs1, D.sideType hs2,
    D.separated hs1 hs2.1 hs2.2.1 hac had hbc hbd⟩

end Jac8

#print axioms Jac8.Setup.local4
