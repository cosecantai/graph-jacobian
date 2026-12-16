/-
  Section 7, Proposition 7.1 (`prop:F`): if `d = 3` and there is a matched pair, then `B ≅ F`.
-/
import Jac8.Harmonic

open Classical

namespace Jac8

variable {V : Type*} [Fintype V]

/-! ### General lemmas -/

namespace GF

/-- An injective and surjective labelling of the vertices by `Fin n` that describes all
neighbourhoods gives an isomorphism. -/
theorem iso_of_nbrs {n : ℕ} (G : SimpleGraph V) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (φ : Fin n → V) (hinj : Function.Injective φ) (hsurj : Function.Surjective φ)
    (hadj : ∀ a, nbrs G (φ a) = (Finset.univ.filter (H.Adj a)).image φ) :
    Nonempty (G ≃g H) := by
  let e : Fin n ≃ V := Equiv.ofBijective φ ⟨hinj, hsurj⟩
  have he : ∀ a b, G.Adj (e a) (e b) ↔ H.Adj a b := by
    intro a b
    show G.Adj (φ a) (φ b) ↔ H.Adj a b
    rw [← mem_nbrs, hadj a, hinj.mem_finset_image]
    simp
  exact ⟨(⟨e, fun {a b} => he a b⟩ : H ≃g G).symm⟩

omit [Fintype V] in
theorem sum_three {R : Type*} [AddCommMonoid R] (g : V → R) {a b c : V} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : ∑ y ∈ ({a, b, c} : Finset V), g y = g a + g b + g c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]

omit [Fintype V] in
theorem card_three {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset V).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

/-- The neighbourhood of a vertex of degree at most three with a known neighbour. -/
theorem nbrs_cases (G : SimpleGraph V) (x a : V) (hd : dg G x ≤ 3) (ha : G.Adj x a) :
    nbrs G x = {a} ∨ (∃ b, b ≠ a ∧ nbrs G x = {a, b}) ∨
      ∃ b c, b ≠ a ∧ c ≠ a ∧ b ≠ c ∧ nbrs G x = {a, b, c} := by
  have hmem : a ∈ nbrs G x := mem_nbrs.mpr ha
  have hins : insert a ((nbrs G x).erase a) = nbrs G x := Finset.insert_erase hmem
  have hcard : ((nbrs G x).erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem hmem]
    unfold dg at hd
    omega
  have h012 : ((nbrs G x).erase a).card = 0 ∨ ((nbrs G x).erase a).card = 1 ∨
      ((nbrs G x).erase a).card = 2 := by omega
  rcases h012 with h | h | h
  · left
    rw [Finset.card_eq_zero] at h
    exact hins.symm.trans (by rw [h]; rfl)
  · right; left
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h
    have hbm : b ∈ (nbrs G x).erase a := by rw [hb]; simp
    exact ⟨b, (Finset.mem_erase.mp hbm).1, hins.symm.trans (by rw [hb])⟩
  · right; right
    obtain ⟨b, c, hbc, hb⟩ := Finset.card_eq_two.mp h
    have hbm : b ∈ (nbrs G x).erase a := by rw [hb]; simp
    have hcm : c ∈ (nbrs G x).erase a := by rw [hb]; simp
    exact ⟨b, c, (Finset.mem_erase.mp hbm).1, (Finset.mem_erase.mp hcm).1, hbc,
      hins.symm.trans (by rw [hb])⟩

/-- The same with two known neighbours. -/
theorem nbrs_cases2 (G : SimpleGraph V) (x a b : V) (hd : dg G x ≤ 3) (ha : G.Adj x a)
    (hb : G.Adj x b) (hab : a ≠ b) :
    nbrs G x = {a, b} ∨ ∃ c, c ≠ a ∧ c ≠ b ∧ nbrs G x = {a, b, c} := by
  have hbm : b ∈ nbrs G x := mem_nbrs.mpr hb
  rcases nbrs_cases G x a hd ha with h | ⟨b', hb', h⟩ | ⟨b', c', hb', hc', hbc', h⟩
  · rw [h, Finset.mem_singleton] at hbm
    exact absurd hbm.symm hab
  · rw [h, Finset.mem_insert, Finset.mem_singleton] at hbm
    rcases hbm with hbm | hbm
    · exact absurd hbm.symm hab
    · left
      rw [h, hbm]
  · rw [h, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hbm
    rcases hbm with hbm | hbm | hbm
    · exact absurd hbm.symm hab
    · right
      exact ⟨c', hc', by rw [hbm]; exact hbc'.symm, by rw [h, hbm]⟩
    · right
      refine ⟨b', hb', by rw [hbm]; exact hbc', ?_⟩
      rw [h, hbm, Finset.pair_comm b' c']

/-- The case analysis of a harmonicity equation at a vertex of degree at most three. -/
theorem harm_cases {R : Type*} [CommRing R] (G : SimpleGraph V) (x a : V) (hd : dg G x ≤ 3)
    (ha : G.Adj x a) (g : V → R) (r : R) (hh : (dg G x : R) * r = ∑ y ∈ nbrs G x, g y) :
    (nbrs G x = {a} ∧ r = g a) ∨
    (∃ b, b ≠ a ∧ G.Adj x b ∧ nbrs G x = {a, b} ∧ 2 * r = g a + g b) ∨
    ∃ b c, b ≠ a ∧ c ≠ a ∧ b ≠ c ∧ G.Adj x b ∧ G.Adj x c ∧ nbrs G x = {a, b, c} ∧
      3 * r = g a + g b + g c := by
  unfold dg at hh
  rcases nbrs_cases G x a hd ha with h | ⟨b, hb, h⟩ | ⟨b, c, hb, hc, hbc, h⟩
  · left
    rw [h, Finset.card_singleton, Finset.sum_singleton, Nat.cast_one, one_mul] at hh
    exact ⟨h, hh⟩
  · right; left
    have hb' : G.Adj x b := by rw [← mem_nbrs, h]; simp
    rw [h, Finset.card_pair hb.symm, Finset.sum_pair hb.symm] at hh
    exact ⟨b, hb, hb', h, by exact_mod_cast hh⟩
  · right; right
    have hb' : G.Adj x b := by rw [← mem_nbrs, h]; simp
    have hc' : G.Adj x c := by rw [← mem_nbrs, h]; simp
    rw [h, card_three hb.symm hc.symm hbc, sum_three g hb.symm hc.symm hbc] at hh
    exact ⟨b, c, hb, hc, hbc, hb', hc', h, by exact_mod_cast hh⟩

omit [Fintype V] in
/-- A set of vertices closed under taking neighbours other than `c` is closed under walks
avoiding `c`. -/
theorem walk_closed (G : SimpleGraph V) (A : V → Prop) (c : V)
    (hA : ∀ x y, A x → G.Adj x y → y ≠ c → A y) :
    ∀ {a b : V} (p : G.Walk a b), c ∉ p.support → A a → A b := by
  intro a b p
  induction p with
  | nil => intro _ h; exact h
  | @cons a b' d h p ih =>
    intro hc ha
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hc
    exact ih hc.2 (hA _ _ ha h (fun e => hc.2 (by rw [← e]; exact p.start_mem_support)))

/-- No vertex `c` separates a set `A` from a vertex outside `A`. -/
theorem no_cut {G : SimpleGraph V} (h : TwoConn G) (A : V → Prop) (c a b : V)
    (hac : a ≠ c) (hbc : b ≠ c) (ha : A a) (hb : ¬ A b)
    (hA : ∀ x y, A x → G.Adj x y → y ≠ c → A y) : False := by
  obtain ⟨p, hp⟩ := h.2 c a b hac hbc
  exact hb (walk_closed G A c hA p hp ha)

end GF

open GF

namespace Setup

variable (S : Setup V)

theorem gf_M_eq (i j : V) : S.M i j = S.f j i := rfl

theorem gf_vNU (y : V) : y = S.v ∨ y ∈ S.N ∨ y ∈ S.U := by
  by_cases h1 : y = S.v
  · exact Or.inl h1
  by_cases h2 : S.B.Adj S.v y
  · exact Or.inr (Or.inl (S.mem_N.mpr h2))
  · exact Or.inr (Or.inr (S.mem_U.mpr ⟨h1, h2⟩))

theorem gf_U_nbr_ne_v {x b : V} (hx : x ∈ S.U) (h : S.B.Adj x b) : b ≠ S.v := by
  rintro rfl
  exact (S.mem_U.mp hx).2 h.symm

theorem gf_f_harm_Z (hP : S.PotFacts) (j z : V) (hj : z ≠ j) (hv : z ≠ S.v) :
    (dg S.B z : ℤ) * S.f j z = ∑ y ∈ nbrs S.B z, S.f j y := by
  have h := congrFun (hP.lap_f j) z
  rw [lap_eq, dipole_apply, ite_eq_right hj, ite_eq_right hv] at h
  linarith

end Setup

/-! ### The configuration -/

/-- `d = 3`, `N = {i₁, i₂, i₃}` with matched pair `{i₂, i₃}`, and `t` is a vertex of the
crossing component `T`. -/
structure CfgF (S : Setup V) (t i₁ i₂ i₃ : V) : Prop where
  hP : S.PotFacts
  hH : S.HarmFacts
  h5 : S.Sec5Facts
  cross : S.IsCross t
  hd : S.d = 3
  ne12 : i₁ ≠ i₂
  ne13 : i₁ ≠ i₃
  ne23 : i₂ ≠ i₃
  hN : S.N = {i₁, i₂, i₃}
  f11 : S.f i₁ i₁ = 6
  f12 : S.f i₁ i₂ = 1
  f13 : S.f i₁ i₃ = 1
  f22 : S.f i₂ i₂ = 5
  f33 : S.f i₃ i₃ = 5
  f23 : S.f i₂ i₃ = 2

namespace CfgF

variable {S : Setup V} {t i₁ i₂ i₃ : V} (C : CfgF S t i₁ i₂ i₃)
include C

theorem f21 : S.f i₂ i₁ = 1 := by rw [C.hP.f_symm]; exact C.f12
theorem f31 : S.f i₃ i₁ = 1 := by rw [C.hP.f_symm]; exact C.f13
theorem f32 : S.f i₃ i₂ = 2 := by rw [C.hP.f_symm]; exact C.f23

/-- The configuration is symmetric in `i₂` and `i₃`. -/
theorem symm : CfgF S t i₁ i₃ i₂ where
  hP := C.hP
  hH := C.hH
  h5 := C.h5
  cross := C.cross
  hd := C.hd
  ne12 := C.ne13
  ne13 := C.ne12
  ne23 := C.ne23.symm
  hN := by rw [C.hN, Finset.pair_comm i₂ i₃]
  f11 := C.f11
  f12 := C.f13
  f13 := C.f12
  f22 := C.f33
  f33 := C.f22
  f23 := C.f32

theorem mem1 : i₁ ∈ S.N := by rw [C.hN]; simp
theorem mem2 : i₂ ∈ S.N := by rw [C.hN]; simp
theorem mem3 : i₃ ∈ S.N := by rw [C.hN]; simp

theorem N_cases {x : V} (hx : x ∈ S.N) : x = i₁ ∨ x = i₂ ∨ x = i₃ := by
  rw [C.hN] at hx
  simpa using hx

theorem sumN {R : Type*} [AddCommMonoid R] (g : V → R) :
    ∑ i ∈ S.N, g i = g i₁ + g i₂ + g i₃ := by
  rw [C.hN, sum_three g C.ne12 C.ne13 C.ne23]

theorem adj1 : S.B.Adj S.v i₁ := S.mem_N.mp C.mem1
theorem adj2 : S.B.Adj S.v i₂ := S.mem_N.mp C.mem2
theorem adj3 : S.B.Adj S.v i₃ := S.mem_N.mp C.mem3

theorem ne1v : i₁ ≠ S.v := S.ne_v_of_mem_N C.mem1
theorem ne2v : i₂ ≠ S.v := S.ne_v_of_mem_N C.mem2
theorem ne3v : i₃ ≠ S.v := S.ne_v_of_mem_N C.mem3

theorem dg_le (x : V) : dg S.B x ≤ 3 := by
  have h1 := S.hmax x
  have h2 := C.hd
  unfold Setup.d at h2
  omega

theorem kval : (1 : ℚ) / (8 - (S.d : ℚ)) = 1 / 5 := by
  rw [C.hd]; norm_num

theorem matched23 : S.Matched i₂ i₃ := ⟨C.mem2, C.mem3, C.ne23, C.f32⟩

theorem matched_cases {i j : V} (h : S.Matched i j) :
    (i = i₂ ∧ j = i₃) ∨ (i = i₃ ∧ j = i₂) := by
  obtain ⟨hi, hj, hij, hM⟩ := h
  rw [Setup.gf_M_eq] at hM
  have e1 := C.f12
  have e2 := C.f13
  have e3 := C.f21
  have e4 := C.f31
  rcases C.N_cases hi with h1 | h1 | h1 <;> rcases C.N_cases hj with h2 | h2 | h2 <;>
    rw [h1, h2] at hM hij <;>
    first
      | exact absurd rfl hij
      | exact Or.inl ⟨h1, h2⟩
      | exact Or.inr ⟨h1, h2⟩
      | (exfalso; omega)

theorem same_cases {i j : V} (h : S.SameClass i j) :
    i = j ∨ (i = i₂ ∧ j = i₃) ∨ (i = i₃ ∧ j = i₂) := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (C.matched_cases h)

theorem nsc12 : ¬ S.SameClass i₁ i₂ := by
  intro h
  rcases C.same_cases h with h | ⟨h, _⟩ | ⟨h, _⟩
  · exact C.ne12 h
  · exact C.ne12 h
  · exact C.ne13 h

theorem nsc21 : ¬ S.SameClass i₂ i₁ := by
  intro h
  rcases C.same_cases h with h | ⟨_, h⟩ | ⟨_, h⟩
  · exact C.ne12 h.symm
  · exact C.ne13 h
  · exact C.ne12 h

theorem nsc13 : ¬ S.SameClass i₁ i₃ := C.symm.nsc12
theorem nsc31 : ¬ S.SameClass i₃ i₁ := C.symm.nsc21

theorem nadj12 : ¬ S.B.Adj i₁ i₂ := C.h5.nonadj i₁ C.mem1 i₂ C.mem2 C.nsc12
theorem nadj13 : ¬ S.B.Adj i₁ i₃ := C.symm.nadj12

theorem c23 : S.c i₂ i₃ = 11 / 15 := by
  rw [C.h5.c_matched i₂ i₃ C.matched23, C.hd]; norm_num

theorem nadj23 : ¬ S.B.Adj i₂ i₃ := by
  intro h
  have hc := C.c23
  unfold Setup.c at hc
  rw [ite_eq_left h] at hc
  have h0 : 0 ≤ ∑ x ∈ (nbrs S.B i₂).filter (· ∈ S.U), S.p x i₃ :=
    Finset.sum_nonneg fun x hx => C.hH.p_nonneg x (Finset.mem_filter.mp hx).2 i₃ C.mem3
  linarith

theorem psum {x : V} (hx : x ∈ S.U) : S.p x i₁ + S.p x i₂ + S.p x i₃ = 1 := by
  have h := C.hH.p_sum x hx
  rwa [C.sumN] at h

theorem feq1 {x : V} (hx : x ∈ S.U) : (S.f i₁ x : ℚ) = 1 + 5 * S.p x i₁ := by
  have h := C.h5.f_eq x hx i₁ C.mem1
  rw [C.sumN] at h
  simp only [Setup.gf_M_eq, C.f11, C.f12, C.f13] at h
  rw [h]; push_cast; ring

theorem feq2 {x : V} (hx : x ∈ S.U) : (S.f i₂ x : ℚ) = 1 + 4 * S.p x i₂ + S.p x i₃ := by
  have h := C.h5.f_eq x hx i₂ C.mem2
  rw [C.sumN] at h
  simp only [Setup.gf_M_eq, C.f21, C.f22, C.f23] at h
  rw [h]; push_cast; ring

theorem feq3 {x : V} (hx : x ∈ S.U) : (S.f i₃ x : ℚ) = 1 + S.p x i₂ + 4 * S.p x i₃ := by
  have h := C.symm.feq2 hx
  linarith

theorem fsum {x : V} (hx : x ≠ S.v) : S.f i₁ x + S.f i₂ x + S.f i₃ x = 8 := by
  have h := C.hP.f_sum x hx
  rwa [C.sumN] at h

theorem pN_self {i : V} (hi : i ∈ S.N) : S.p i i = 1 := by
  rw [C.hH.p_isHarm.1 i hi i hi, ite_eq_left rfl]

theorem pN_ne {i j : V} (hi : i ∈ S.N) (hj : j ∈ S.N) (hij : i ≠ j) : S.p i j = 0 := by
  rw [C.hH.p_isHarm.1 i hi j hj, ite_eq_right hij]

/-! ### The crossing component `T` and the other components -/

theorem T_U {x : V} (hx : S.IG.Reachable t x) : x ∈ S.U := S.reach_mem_U C.cross.mem hx

theorem T_touch {x i : V} (hx : S.IG.Reachable t x) (hi : i ∈ S.N) : S.Touches x i := by
  obtain ⟨y, hy, hyi⟩ := C.cross.touches_all i hi
  exact ⟨y, hx.symm.trans hy, hyi⟩

theorem T_ge {x : V} (hx : S.IG.Reachable t x) :
    2 ≤ S.f i₁ x ∧ 2 ≤ S.f i₂ x ∧ 2 ≤ S.f i₃ x :=
  ⟨C.h5.f_ge_two x (C.T_U hx) i₁ C.mem1 (C.T_touch hx C.mem1),
   C.h5.f_ge_two x (C.T_U hx) i₂ C.mem2 (C.T_touch hx C.mem2),
   C.h5.f_ge_two x (C.T_U hx) i₃ C.mem3 (C.T_touch hx C.mem3)⟩

theorem uniq {i x x' : V} (hi : i ∈ S.N) (h : S.B.Adj i x) (hT : S.IG.Reachable t x)
    (h' : S.B.Adj i x') (hT' : S.IG.Reachable t x') : x = x' :=
  (C.cross.nbr_unique i hi).unique ⟨h, hT⟩ ⟨h', hT'⟩

/-- A neighbour of a vertex of `T` lies in `N` or in `T`. -/
theorem T_nbr {x b : V} (hx : S.IG.Reachable t x) (h : S.B.Adj x b) :
    b ∈ S.N ∨ S.IG.Reachable t b := by
  rcases S.nbr_of_U (C.T_U hx) h with hb | hb
  · exact Or.inl hb
  · exact Or.inr (hx.trans (SimpleGraph.Adj.reachable ⟨h, C.T_U hx, hb⟩))

theorem Y_touch {y : V} (hy : y ∈ S.U) (hT : ¬ S.IG.Reachable t y) :
    ¬ S.Touches y i₁ ∧ S.Touches y i₂ ∧ S.Touches y i₃ := by
  obtain ⟨i, j, hm, h⟩ := C.cross.other y hy hT
  rcases C.matched_cases hm with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> rw [hi, hj] at h
  · refine ⟨fun ht => ?_, (h i₂ C.mem2).mpr (Or.inl rfl), (h i₃ C.mem3).mpr (Or.inr rfl)⟩
    rcases (h i₁ C.mem1).mp ht with e | e
    · exact C.ne12 e
    · exact C.ne13 e
  · refine ⟨fun ht => ?_, (h i₂ C.mem2).mpr (Or.inr rfl), (h i₃ C.mem3).mpr (Or.inl rfl)⟩
    rcases (h i₁ C.mem1).mp ht with e | e
    · exact C.ne13 e
    · exact C.ne12 e

/-- A neighbour of a vertex outside `T` is `i₂`, `i₃` or an interior vertex outside `T`. -/
theorem Y_nbr {y b : V} (hy : y ∈ S.U) (hT : ¬ S.IG.Reachable t y) (h : S.B.Adj y b) :
    b = i₂ ∨ b = i₃ ∨ (b ∈ S.U ∧ ¬ S.IG.Reachable t b) := by
  rcases S.nbr_of_U hy h with hb | hb
  · rcases C.N_cases hb with e | e | e
    · exact absurd ⟨y, SimpleGraph.Reachable.refl _, e ▸ h⟩ (C.Y_touch hy hT).1
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · refine Or.inr (Or.inr ⟨hb, fun hTb => hT ?_⟩)
    exact hTb.trans (SimpleGraph.Adj.reachable ⟨h.symm, hb, hy⟩)

theorem Y_p {y : V} (hy : y ∈ S.U) (hT : ¬ S.IG.Reachable t y) :
    S.p y i₁ = 0 ∧ 0 < S.p y i₂ ∧ 0 < S.p y i₃ ∧ S.p y i₂ + S.p y i₃ = 1 := by
  obtain ⟨h1, h2, h3⟩ := C.Y_touch hy hT
  have e1 : S.p y i₁ = 0 :=
    le_antisymm (not_lt.mp fun h => h1 ((C.hH.p_pos_iff y hy i₁ C.mem1).mp h))
      (C.hH.p_nonneg y hy i₁ C.mem1)
  refine ⟨e1, (C.hH.p_pos_iff y hy i₂ C.mem2).mpr h2, (C.hH.p_pos_iff y hy i₃ C.mem3).mpr h3, ?_⟩
  have := C.psum hy
  linarith

theorem Y_f1 {y : V} (hy : y ∈ S.U) (hT : ¬ S.IG.Reachable t y) : S.f i₁ y = 1 := by
  have h := C.feq1 hy
  rw [(C.Y_p hy hT).1] at h
  have h' : (S.f i₁ y : ℚ) = (1 : ℤ) := by rw [h]; norm_num
  exact_mod_cast h'

/-- (7.2): the values on the components other than `T`. -/
theorem Y_thirds {y : V} (hy : y ∈ S.U) (hT : ¬ S.IG.Reachable t y) :
    (S.p y i₂ = 2 / 3 ∧ S.f i₂ y = 4) ∨ (S.p y i₂ = 1 / 3 ∧ S.f i₂ y = 3) := by
  obtain ⟨_, h2, h3, hs⟩ := C.Y_p hy hT
  have e := C.feq2 hy
  have l1 : ((2 : ℤ) : ℚ) < (S.f i₂ y : ℚ) := by push_cast; linarith
  have l2 : (S.f i₂ y : ℚ) < ((5 : ℤ) : ℚ) := by push_cast; linarith
  have l1' : 2 < S.f i₂ y := by exact_mod_cast l1
  have l2' : S.f i₂ y < 5 := by exact_mod_cast l2
  have h34 : S.f i₂ y = 4 ∨ S.f i₂ y = 3 := by omega
  rcases h34 with h | h
  · left
    rw [h] at e
    push_cast at e
    exact ⟨by linarith, h⟩
  · right
    rw [h] at e
    push_cast at e
    exact ⟨by linarith, h⟩

/-! ### The values on `T` -/

/-- The values at the neighbour of `i₁` in `T`. -/
theorem x1_vals {x : V} (ha : S.B.Adj i₁ x) (hT : S.IG.Reachable t x) :
    S.f i₁ x = 4 ∧ S.f i₂ x = 2 := by
  have hU := C.T_U hT
  have h2 := C.cross.nbr_p i₁ C.mem1 x ha hT i₂ C.mem2 C.nsc12
  have h3 := C.cross.nbr_p i₁ C.mem1 x ha hT i₃ C.mem3 C.nsc13
  rw [C.kval] at h2 h3
  have hs := C.psum hU
  have e1 := C.feq1 hU
  have e2 := C.feq2 hU
  have a1 : (S.f i₁ x : ℚ) = (4 : ℤ) := by push_cast; linarith
  have a2 : (S.f i₂ x : ℚ) = (2 : ℤ) := by push_cast; linarith
  exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩

/-- The values at the neighbour of `i₂` in `T`. -/
theorem x2_vals {x : V} (ha : S.B.Adj i₂ x) (hT : S.IG.Reachable t x) :
    S.p x i₁ = 1 / 5 ∧ S.f i₁ x = 2 := by
  have hU := C.T_U hT
  have h1 := C.cross.nbr_p i₂ C.mem2 x ha hT i₁ C.mem1 C.nsc21
  rw [C.kval] at h1
  have e1 := C.feq1 hU
  have a1 : (S.f i₁ x : ℚ) = (2 : ℤ) := by push_cast; linarith
  exact ⟨h1, by exact_mod_cast a1⟩

/-- Mixed integrality: `f₂ = f₃` on `T`, provided there is a second component. -/
theorem T_eq {x y : V} (hT : S.IG.Reachable t x) (hy : y ∈ S.U)
    (hyT : ¬ S.IG.Reachable t y) : S.f i₂ x = S.f i₃ x := by
  have hU := C.T_U hT
  have hmix := C.hH.mixed x hU y hy (fun h => hyT (hT.trans h))
  simp only [C.sumN, Setup.gf_M_eq, C.f11, C.f12, C.f13, C.f21, C.f31, C.f22, C.f33, C.f23,
    C.f32] at hmix
  push_cast at hmix
  obtain ⟨hy1, _, _, hys⟩ := C.Y_p hy hyT
  have hs := C.psum hU
  have e2 := C.feq2 hU
  have e3 := C.feq3 hU
  have hy3 : S.p y i₃ = 1 - S.p y i₂ := by linarith
  rw [hy1, hy3] at hmix
  have key : (S.f y x : ℚ) = S.f i₂ x * S.p y i₂ + S.f i₃ x * (1 - S.p y i₂) := by
    rw [← hmix, e2, e3]
    linear_combination hs
  obtain ⟨g1, g2, g3⟩ := C.T_ge hT
  have hsum := C.fsum (S.mem_U.mp hU).1
  rcases C.Y_thirds hy hyT with ⟨hb, _⟩ | ⟨hb, _⟩
  · rw [hb] at key
    have k : ((3 * S.f y x : ℤ) : ℚ) = ((2 * S.f i₂ x + S.f i₃ x : ℤ) : ℚ) := by
      push_cast; linarith
    have k' : 3 * S.f y x = 2 * S.f i₂ x + S.f i₃ x := by exact_mod_cast k
    omega
  · rw [hb] at key
    have k : ((3 * S.f y x : ℤ) : ℚ) = ((S.f i₂ x + 2 * S.f i₃ x : ℤ) : ℚ) := by
      push_cast; linarith
    have k' : 3 * S.f y x = S.f i₂ x + 2 * S.f i₃ x := by exact_mod_cast k
    omega

/-! ### The neighbourhoods of the boundary vertices -/

theorem nbrs1 {x₁ : V} (ha : S.B.Adj i₁ x₁) (hT : S.IG.Reachable t x₁) :
    nbrs S.B i₁ = {S.v, x₁} := by
  ext y
  simp only [mem_nbrs, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hy
    rcases S.gf_vNU y with h | h | h
    · exact Or.inl h
    · exfalso
      rcases C.N_cases h with e | e | e
      · rw [e] at hy; exact S.B.loopless.irrefl _ hy
      · rw [e] at hy; exact C.nadj12 hy
      · rw [e] at hy; exact C.nadj13 hy
    · right
      by_cases hTy : S.IG.Reachable t y
      · exact C.uniq C.mem1 hy hTy ha hT
      · exact absurd ⟨y, SimpleGraph.Reachable.refl _, hy.symm⟩ (C.Y_touch h hTy).1
  · rintro (e | e)
    · rw [e]; exact C.adj1.symm
    · rw [e]; exact ha

theorem nbr2 {x₂ y : V} (ha : S.B.Adj i₂ x₂) (hT : S.IG.Reachable t x₂) (hy : S.B.Adj i₂ y) :
    y = S.v ∨ y = x₂ ∨ (y ∈ S.U ∧ ¬ S.IG.Reachable t y) := by
  rcases S.gf_vNU y with h | h | h
  · exact Or.inl h
  · exfalso
    rcases C.N_cases h with e | e | e
    · rw [e] at hy; exact C.nadj12 hy.symm
    · rw [e] at hy; exact S.B.loopless.irrefl _ hy
    · rw [e] at hy; exact C.nadj23 hy
  · by_cases hTy : S.IG.Reachable t y
    · exact Or.inr (Or.inl (C.uniq C.mem2 hy hTy ha hT))
    · exact Or.inr (Or.inr ⟨h, hTy⟩)

/-- The vertex `i₂` has degree `3`: it has a neighbour `y₂` in a component other than `T`. -/
theorem exists_y {x₂ : V} (ha : S.B.Adj i₂ x₂) (hT : S.IG.Reachable t x₂) :
    ∃ y₂, y₂ ∈ S.U ∧ ¬ S.IG.Reachable t y₂ ∧ nbrs S.B i₂ = {S.v, x₂, y₂} := by
  have hU := C.T_U hT
  have hxv : x₂ ≠ S.v := (S.mem_U.mp hU).1
  rcases nbrs_cases2 S.B i₂ S.v x₂ (C.dg_le i₂) C.adj2.symm ha hxv.symm with
    h | ⟨c, hcv, hcx, h⟩
  · exfalso
    have hl := congrFun (C.hP.lap_f i₂) i₂
    rw [lap_apply, h, Finset.sum_pair hxv.symm, dipole_apply, ite_eq_left rfl,
      ite_eq_right C.ne2v, C.hP.f_v, C.f22] at hl
    have hf : S.f i₂ x₂ = 2 := by omega
    have hh := S.gf_f_harm_Z C.hP i₂ x₂ (S.ne_of_mem_U_of_mem_N hU C.mem2) hxv
    have e22 := C.f22
    rcases harm_cases S.B x₂ i₂ (C.dg_le x₂) ha.symm (S.f i₂) (S.f i₂ x₂) hh with
      ⟨_, h1⟩ | ⟨b, hb, hab, _, h1⟩ | ⟨b, c, hb, hc, hbc, hab, hac, _, h1⟩
    · omega
    · have := (C.hP.f_bounds i₂ b C.ne2v hb (S.gf_U_nbr_ne_v hU hab)).1
      omega
    · have := (C.hP.f_bounds i₂ b C.ne2v hb (S.gf_U_nbr_ne_v hU hab)).1
      have := (C.hP.f_bounds i₂ c C.ne2v hc (S.gf_U_nbr_ne_v hU hac)).1
      omega
  · have hc : S.B.Adj i₂ c := by rw [← mem_nbrs, h]; simp
    rcases C.nbr2 ha hT hc with h1 | h1 | h1
    · exact absurd h1 hcv
    · exact absurd h1 hcx
    · exact ⟨c, h1.1, h1.2, h⟩

/-- The harmonic measure at the neighbour of `i₂` in `T`. -/
theorem x2_p {x y : V} (ha : S.B.Adj i₂ x) (hT : S.IG.Reachable t x) (hy : y ∈ S.U)
    (hyT : ¬ S.IG.Reachable t y) : S.p x i₃ = 2 / 5 ∧ S.f i₂ x = 3 := by
  have hU := C.T_U hT
  obtain ⟨h1, h2⟩ := C.x2_vals ha hT
  have he := C.T_eq hT hy hyT
  have hsum := C.fsum (S.mem_U.mp hU).1
  have f2 : S.f i₂ x = 3 := by omega
  have f3 : S.f i₃ x = 3 := by omega
  have e2 := C.feq2 hU
  have e3 := C.feq3 hU
  rw [f2] at e2
  rw [f3] at e3
  push_cast at e2 e3
  exact ⟨by linarith, f2⟩

/-- The harmonic measure at `y₂`. -/
theorem y2_p {x₂ y₂ : V} (hT : S.IG.Reachable t x₂) (hy : y₂ ∈ S.U)
    (hyT : ¬ S.IG.Reachable t y₂) (hn : nbrs S.B i₂ = {S.v, x₂, y₂}) :
    S.p y₂ i₂ = 2 / 3 ∧ S.p y₂ i₃ = 1 / 3 := by
  have ha : S.B.Adj i₂ x₂ := by rw [← mem_nbrs, hn]; simp
  have hU := C.T_U hT
  have hxv : S.v ≠ x₂ := (S.mem_U.mp hU).1.symm
  have hyv : S.v ≠ y₂ := (S.mem_U.mp hy).1.symm
  have hxy : x₂ ≠ y₂ := fun e => hyT (by rw [← e]; exact hT)
  have hvU : S.v ∉ S.U := by simp
  have hc := C.c23
  unfold Setup.c at hc
  rw [ite_eq_right C.nadj23, Finset.sum_filter, hn, sum_three _ hxv hyv hxy, ite_eq_right hvU,
    ite_eq_left hU, ite_eq_left hy] at hc
  have := (C.x2_p ha hT hy hyT).1
  obtain ⟨_, _, _, hs⟩ := C.Y_p hy hyT
  constructor <;> linarith

/-! ### The component `T` -/

theorem exists_z {x₁ y : V} (ha : S.B.Adj i₁ x₁) (hT : S.IG.Reachable t x₁) (hy : y ∈ S.U)
    (hyT : ¬ S.IG.Reachable t y) :
    ∃ z, S.IG.Reachable t z ∧ S.B.Adj x₁ z ∧ S.f i₁ z = 2 := by
  have hU := C.T_U hT
  have hf := (C.x1_vals ha hT).1
  have hh := S.gf_f_harm_Z C.hP i₁ x₁ (S.ne_of_mem_U_of_mem_N hU C.mem1) (S.mem_U.mp hU).1
  have hnb : ∀ b, b ≠ i₁ → S.B.Adj x₁ b → S.IG.Reachable t b := by
    intro b hb hab
    rcases C.T_nbr hT hab with h | h
    · exfalso
      rcases C.N_cases h with e | e | e
      · exact hb e
      · rw [e] at hab
        have := (C.x2_vals hab.symm hT).2
        omega
      · rw [e] at hab
        have := (C.symm.x2_vals hab.symm hT).2
        omega
    · exact h
  have hval : ∀ b, S.IG.Reachable t b → S.f i₁ b = 4 ∨ S.f i₁ b = 2 := by
    intro b hb
    have := C.T_eq hb hy hyT
    obtain ⟨g1, g2, g3⟩ := C.T_ge hb
    have := C.fsum (S.mem_U.mp (C.T_U hb)).1
    omega
  have e11 := C.f11
  rcases harm_cases S.B x₁ i₁ (C.dg_le x₁) ha.symm (S.f i₁) (S.f i₁ x₁) hh with
    ⟨_, h1⟩ | ⟨b, hb, hab, _, h1⟩ | ⟨b, c, hb, hc, hbc, hab, hac, _, h1⟩
  · omega
  · exact ⟨b, hnb b hb hab, hab, by omega⟩
  · rcases hval b (hnb b hb hab) with h | h
    · exact ⟨c, hnb c hc hac, hac, by omega⟩
    · exact ⟨b, hnb b hb hab, hab, h⟩

theorem nbrs_z {x₁ z : V} (ha : S.B.Adj i₁ x₁) (hT : S.IG.Reachable t x₁)
    (hz : S.IG.Reachable t z) (hxz : S.B.Adj x₁ z) (hfz : S.f i₁ z = 2) :
    nbrs S.B z = {x₁, i₂, i₃} := by
  have hU := C.T_U hz
  have hzv := (S.mem_U.mp hU).1
  have hh := S.gf_f_harm_Z C.hP i₁ z (S.ne_of_mem_U_of_mem_N hU C.mem1) hzv
  have hf := (C.x1_vals ha hT).1
  have e11 := C.f11
  have hpos : ∀ b, S.B.Adj z b → 1 ≤ S.f i₁ b := by
    intro b hb
    by_cases e : b = i₁
    · rw [e]; omega
    · exact (C.hP.f_bounds i₁ b C.ne1v e (S.gf_U_nbr_ne_v hU hb)).1
  have hone : ∀ b, S.B.Adj z b → S.f i₁ b = 1 → b = i₂ ∨ b = i₃ := by
    intro b hb h1
    rcases C.T_nbr hz hb with h | h
    · rcases C.N_cases h with e | e | e
      · rw [e] at h1; omega
      · exact Or.inl e
      · exact Or.inr e
    · have := (C.T_ge h).1
      omega
  rcases harm_cases S.B z x₁ (C.dg_le z) hxz.symm (S.f i₁) (S.f i₁ z) hh with
    ⟨_, h1⟩ | ⟨b, hb, hab, _, h1⟩ | ⟨b, c, hb, hc, hbc, hab, hac, hn, h1⟩
  · omega
  · have := hpos b hab
    omega
  · have p1 := hpos b hab
    have p2 := hpos c hac
    rcases hone b hab (by omega) with e1 | e1 <;> rcases hone c hac (by omega) with e2 | e2
    · exact absurd (e1.trans e2.symm) hbc
    · rw [hn, e1, e2]
    · rw [hn, e1, e2, Finset.pair_comm i₃ i₂]
    · exact absurd (e1.trans e2.symm) hbc

/-- `T = {x₁, z}`: otherwise `x₁` would be a cut vertex. -/
theorem T_two {x₁ z y₂ y₃ : V} (hT : S.IG.Reachable t x₁)
    (hn1 : nbrs S.B i₁ = {S.v, x₁}) (hn2 : nbrs S.B i₂ = {S.v, z, y₂})
    (hn3 : nbrs S.B i₃ = {S.v, z, y₃})
    (hy2 : ¬ S.IG.Reachable t y₂) (hy3 : ¬ S.IG.Reachable t y₃)
    (hnz : nbrs S.B z = {x₁, i₂, i₃}) {w : V} (hw : S.IG.Reachable t w) : w = x₁ ∨ w = z := by
  by_contra hcon
  rw [not_or] at hcon
  refine no_cut S.two (fun u => S.IG.Reachable t u ∧ u ≠ x₁ ∧ u ≠ z) x₁ w S.v hcon.1
    (S.mem_U.mp (C.T_U hT)).1.symm ⟨hw, hcon⟩ (fun h => (S.mem_U.mp (C.T_U h.1)).1 rfl) ?_
  rintro u y ⟨hu, hu1, hu2⟩ huy hy1
  have huU := C.T_U hu
  have huv := (S.mem_U.mp huU).1
  rcases C.T_nbr hu huy with h | h
  · exfalso
    rcases C.N_cases h with e | e | e
    · rw [e] at huy
      have hm : u ∈ nbrs S.B i₁ := mem_nbrs.mpr huy.symm
      rw [hn1, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with e' | e'
      · exact huv e'
      · exact hu1 e'
    · rw [e] at huy
      have hm : u ∈ nbrs S.B i₂ := mem_nbrs.mpr huy.symm
      rw [hn2, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with e' | e' | e'
      · exact huv e'
      · exact hu2 e'
      · exact hy2 (by rw [← e']; exact hu)
    · rw [e] at huy
      have hm : u ∈ nbrs S.B i₃ := mem_nbrs.mpr huy.symm
      rw [hn3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with e' | e' | e'
      · exact huv e'
      · exact hu2 e'
      · exact hy3 (by rw [← e']; exact hu)
  · refine ⟨h, hy1, fun e => ?_⟩
    rw [e] at huy
    have hm : u ∈ nbrs S.B z := mem_nbrs.mpr huy.symm
    rw [hnz, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with e' | e' | e'
    · exact hu1 e'
    · exact S.not_mem_U_of_mem_N C.mem2 (by rw [← e']; exact huU)
    · exact S.not_mem_U_of_mem_N C.mem3 (by rw [← e']; exact huU)

theorem nbrs_x1 {x₁ z y₂ y₃ : V} (ha : S.B.Adj i₁ x₁) (hT : S.IG.Reachable t x₁)
    (hxz : S.B.Adj x₁ z) (hn2 : nbrs S.B i₂ = {S.v, z, y₂}) (hn3 : nbrs S.B i₃ = {S.v, z, y₃})
    (hy2 : ¬ S.IG.Reachable t y₂) (hy3 : ¬ S.IG.Reachable t y₃)
    (hTT : ∀ w, S.IG.Reachable t w → w = x₁ ∨ w = z) : nbrs S.B x₁ = {i₁, z} := by
  have hxv := (S.mem_U.mp (C.T_U hT)).1
  ext u
  simp only [mem_nbrs, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hu
    rcases C.T_nbr hT hu with h | h
    · rcases C.N_cases h with e | e | e
      · exact Or.inl e
      · exfalso
        rw [e] at hu
        have hm : x₁ ∈ nbrs S.B i₂ := mem_nbrs.mpr hu.symm
        rw [hn2, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with e' | e' | e'
        · exact hxv e'
        · exact S.B.ne_of_adj hxz e'
        · exact hy2 (by rw [← e']; exact hT)
      · exfalso
        rw [e] at hu
        have hm : x₁ ∈ nbrs S.B i₃ := mem_nbrs.mpr hu.symm
        rw [hn3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with e' | e' | e'
        · exact hxv e'
        · exact S.B.ne_of_adj hxz e'
        · exact hy3 (by rw [← e']; exact hT)
    · rcases hTT u h with e | e
      · exact absurd e.symm (S.B.ne_of_adj hu)
      · exact Or.inr e
  · rintro (e | e)
    · rw [e]; exact ha.symm
    · rw [e]; exact hxz

/-! ### The component `Y` -/

/-- A vertex outside `T` with value `2/3` is `y₂`: otherwise `y₂` would be a cut vertex. -/
theorem Y_one {x₂ x₃ y₂ y₃ : V} (hT2 : S.IG.Reachable t x₂) (hT3 : S.IG.Reachable t x₃)
    (hn2 : nbrs S.B i₂ = {S.v, x₂, y₂}) (hn3 : nbrs S.B i₃ = {S.v, x₃, y₃})
    (hy2U : y₂ ∈ S.U) (hp3 : S.p y₃ i₂ = 1 / 3) {y : V} (hy : y ∈ S.U)
    (hyT : ¬ S.IG.Reachable t y) (hpy : S.p y i₂ = 2 / 3) : y = y₂ := by
  by_contra hne
  have hvU : S.v ∉ S.U := by simp
  refine no_cut S.two
    (fun u => u ∈ S.U ∧ ¬ S.IG.Reachable t u ∧ S.p u i₂ = 2 / 3 ∧ u ≠ y₂) y₂ y S.v hne
    (S.mem_U.mp hy2U).1.symm ⟨hy, hyT, hpy, hne⟩ (fun h => hvU h.1) ?_
  rintro u b ⟨hu, huT, hup, hu2⟩ hub hb
  have hall : ∀ b', S.B.Adj u b' → b' ∈ S.U ∧ ¬ S.IG.Reachable t b' := by
    intro b' hb'
    rcases C.Y_nbr hu huT hb' with e | e | e
    · exfalso
      rw [e] at hb'
      have hm : u ∈ nbrs S.B i₂ := mem_nbrs.mpr hb'.symm
      rw [hn2, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with e' | e' | e'
      · exact (S.mem_U.mp hu).1 e'
      · exact huT (by rw [e']; exact hT2)
      · exact hu2 e'
    · exfalso
      rw [e] at hb'
      have hm : u ∈ nbrs S.B i₃ := mem_nbrs.mpr hb'.symm
      rw [hn3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with e' | e' | e'
      · exact (S.mem_U.mp hu).1 e'
      · exact huT (by rw [e']; exact hT3)
      · rw [e', hp3] at hup
        norm_num at hup
    · exact e
  have hle : ∀ b' ∈ nbrs S.B u, S.p b' i₂ ≤ S.p u i₂ := by
    intro b' hb'
    obtain ⟨h1, h2⟩ := hall b' (mem_nbrs.mp hb')
    rw [hup]
    rcases C.Y_thirds h1 h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have heq := harm_nbr_eq S.B (fun w => S.p w i₂) u (C.hH.p_isHarm.2 u hu i₂ C.mem2) hle b
    (mem_nbrs.mpr hub)
  obtain ⟨h1, h2⟩ := hall b hub
  exact ⟨h1, h2, by rw [← hup]; exact heq, hb⟩

/-- The interior vertices outside `T` are `y₂` and `y₃`. -/
theorem Y_two {x₂ x₃ y₂ y₃ : V} (hT2 : S.IG.Reachable t x₂) (hT3 : S.IG.Reachable t x₃)
    (hn2 : nbrs S.B i₂ = {S.v, x₂, y₂}) (hn3 : nbrs S.B i₃ = {S.v, x₃, y₃})
    (hy2U : y₂ ∈ S.U) (hy3U : y₃ ∈ S.U) (hp2 : S.p y₂ i₃ = 1 / 3) (hp3 : S.p y₃ i₂ = 1 / 3)
    {y : V} (hy : y ∈ S.U) (hyT : ¬ S.IG.Reachable t y) : y = y₂ ∨ y = y₃ := by
  rcases C.Y_thirds hy hyT with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl (C.Y_one hT2 hT3 hn2 hn3 hy2U hp3 hy hyT h)
  · right
    have hs := (C.Y_p hy hyT).2.2.2
    exact C.symm.Y_one hT3 hT2 hn3 hn2 hy3U hp2 hy hyT (by linarith)

theorem nbrs_y2 {x₂ x₃ y₂ y₃ : V} (hT3 : S.IG.Reachable t x₃)
    (hn2 : nbrs S.B i₂ = {S.v, x₂, y₂}) (hn3 : nbrs S.B i₃ = {S.v, x₃, y₃})
    (hy2U : y₂ ∈ S.U) (hy2 : ¬ S.IG.Reachable t y₂) (h23 : y₂ ≠ y₃)
    (hp2 : S.p y₂ i₂ = 2 / 3)
    (hYY : ∀ y, y ∈ S.U → ¬ S.IG.Reachable t y → y = y₂ ∨ y = y₃) :
    nbrs S.B y₂ = {i₂, y₃} := by
  have hsub : ∀ u, S.B.Adj y₂ u → u = i₂ ∨ u = y₃ := by
    intro u hu
    rcases C.Y_nbr hy2U hy2 hu with e | e | e
    · exact Or.inl e
    · exfalso
      rw [e] at hu
      have hm : y₂ ∈ nbrs S.B i₃ := mem_nbrs.mpr hu.symm
      rw [hn3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with e' | e' | e'
      · exact (S.mem_U.mp hy2U).1 e'
      · exact hy2 (by rw [e']; exact hT3)
      · exact h23 e'
    · rcases hYY u e.1 e.2 with e' | e'
      · exact absurd e'.symm (S.B.ne_of_adj hu)
      · exact Or.inr e'
  have hi2 : S.B.Adj y₂ i₂ := by
    have : y₂ ∈ nbrs S.B i₂ := by rw [hn2]; simp
    exact (mem_nbrs.mp this).symm
  have h3 : S.B.Adj y₂ y₃ := by
    by_contra hna
    have hn : nbrs S.B y₂ = {i₂} := by
      ext u
      simp only [mem_nbrs, Finset.mem_singleton]
      constructor
      · intro hu
        rcases hsub u hu with e | e
        · exact e
        · rw [e] at hu; exact absurd hu hna
      · intro e
        rw [e]; exact hi2
    have hh := C.hH.p_isHarm.2 y₂ hy2U i₂ C.mem2
    unfold dg at hh
    rw [hn, Finset.card_singleton, Finset.sum_singleton, hp2, C.pN_self C.mem2] at hh
    norm_num at hh
  ext u
  simp only [mem_nbrs, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact hsub u
  · rintro (e | e)
    · rw [e]; exact hi2
    · rw [e]; exact h3

end CfgF

/-! ### Conclusion -/

namespace GF

/-- Eight vertices with the neighbourhoods of `F`. -/
theorem iso_of_data (G : SimpleGraph V) (v z i₂ i₃ i₁ x₁ y₂ y₃ : V)
    (hinj : Function.Injective ![v, z, i₂, i₃, i₁, x₁, y₂, y₃])
    (hall : ∀ w, w = v ∨ w = z ∨ w = i₂ ∨ w = i₃ ∨ w = i₁ ∨ w = x₁ ∨ w = y₂ ∨ w = y₃)
    (hv : nbrs G v = {i₁, i₂, i₃}) (hz : nbrs G z = {x₁, i₂, i₃})
    (h2 : nbrs G i₂ = {v, z, y₂}) (h3 : nbrs G i₃ = {v, z, y₃})
    (h1 : nbrs G i₁ = {v, x₁}) (hx : nbrs G x₁ = {i₁, z})
    (hy2 : nbrs G y₂ = {i₂, y₃}) (hy3 : nbrs G y₃ = {i₃, y₂}) : Nonempty (G ≃g graphF) := by
  refine iso_of_nbrs G graphF ![v, z, i₂, i₃, i₁, x₁, y₂, y₃] hinj ?_ ?_
  · intro w
    rcases hall w with e | e | e | e | e | e | e | e
    · exact ⟨0, e.symm⟩
    · exact ⟨1, e.symm⟩
    · exact ⟨2, e.symm⟩
    · exact ⟨3, e.symm⟩
    · exact ⟨4, e.symm⟩
    · exact ⟨5, e.symm⟩
    · exact ⟨6, e.symm⟩
    · exact ⟨7, e.symm⟩
  · have n0 : Finset.univ.filter (graphF.Adj 0) = {4, 2, 3} := by decide
    have n1 : Finset.univ.filter (graphF.Adj 1) = {5, 2, 3} := by decide
    have n2 : Finset.univ.filter (graphF.Adj 2) = {0, 1, 6} := by decide
    have n3 : Finset.univ.filter (graphF.Adj 3) = {0, 1, 7} := by decide
    have n4 : Finset.univ.filter (graphF.Adj 4) = {0, 5} := by decide
    have n5 : Finset.univ.filter (graphF.Adj 5) = {4, 1} := by decide
    have n6 : Finset.univ.filter (graphF.Adj 6) = {2, 7} := by decide
    have n7 : Finset.univ.filter (graphF.Adj 7) = {3, 6} := by decide
    intro a
    fin_cases a
    · show nbrs G v = _
      rw [hv]
      show _ = Finset.image _ (Finset.univ.filter (graphF.Adj 0))
      rw [n0]
      simp only [Finset.image_insert, Finset.image_singleton]
      rfl
    · show nbrs G z = _
      rw [hz]
      show _ = Finset.image _ (Finset.univ.filter (graphF.Adj 1))
      rw [n1]
      simp only [Finset.image_insert, Finset.image_singleton]
      rfl
    · show nbrs G i₂ = _
      rw [h2]
      show _ = Finset.image _ (Finset.univ.filter (graphF.Adj 2))
      rw [n2]
      simp only [Finset.image_insert, Finset.image_singleton]
      rfl
    · show nbrs G i₃ = _
      rw [h3]
      show _ = Finset.image _ (Finset.univ.filter (graphF.Adj 3))
      rw [n3]
      simp only [Finset.image_insert, Finset.image_singleton]
      rfl
    · show nbrs G i₁ = _
      rw [h1]
      show _ = Finset.image _ (Finset.univ.filter (graphF.Adj 4))
      rw [n4]
      simp only [Finset.image_insert, Finset.image_singleton]
      rfl
    · show nbrs G x₁ = _
      rw [hx]
      show _ = Finset.image _ (Finset.univ.filter (graphF.Adj 5))
      rw [n5]
      simp only [Finset.image_insert, Finset.image_singleton]
      rfl
    · show nbrs G y₂ = _
      rw [hy2]
      show _ = Finset.image _ (Finset.univ.filter (graphF.Adj 6))
      rw [n6]
      simp only [Finset.image_insert, Finset.image_singleton]
      rfl
    · show nbrs G y₃ = _
      rw [hy3]
      show _ = Finset.image _ (Finset.univ.filter (graphF.Adj 7))
      rw [n7]
      simp only [Finset.image_insert, Finset.image_singleton]
      rfl

/-- The values of `10 f₁ + f₂` at the eight vertices. -/
def tblF : Fin 8 → ℤ := ![0, 23, 15, 12, 61, 42, 14, 13]

theorem tblF_inj : Function.Injective tblF := by decide

end GF

theorem CfgF.iso {S : Setup V} {t i₁ i₂ i₃ : V} (C : CfgF S t i₁ i₂ i₃) :
    Nonempty (S.B ≃g graphF) := by
  obtain ⟨x₁, ⟨ha1, hT1⟩, -⟩ := C.cross.nbr_unique i₁ C.mem1
  obtain ⟨x₂, ⟨ha2, hT2⟩, -⟩ := C.cross.nbr_unique i₂ C.mem2
  obtain ⟨x₃, ⟨ha3, hT3⟩, -⟩ := C.cross.nbr_unique i₃ C.mem3
  obtain ⟨y₂, hy2U, hy2T, hn2⟩ := C.exists_y ha2 hT2
  obtain ⟨y₃, hy3U, hy3T, hn3⟩ := C.symm.exists_y ha3 hT3
  obtain ⟨z, hzT, hxz, hfz⟩ := C.exists_z ha1 hT1 hy2U hy2T
  have hnz := C.nbrs_z ha1 hT1 hzT hxz hfz
  have hz2 : S.B.Adj i₂ z := by
    have : i₂ ∈ nbrs S.B z := by rw [hnz]; simp
    exact (mem_nbrs.mp this).symm
  have hz3 : S.B.Adj i₃ z := by
    have : i₃ ∈ nbrs S.B z := by rw [hnz]; simp
    exact (mem_nbrs.mp this).symm
  have e2 : x₂ = z := C.uniq C.mem2 ha2 hT2 hz2 hzT
  have e3 : x₃ = z := C.uniq C.mem3 ha3 hT3 hz3 hzT
  rw [e2] at hn2
  rw [e3] at hn3
  have hn1 := C.nbrs1 ha1 hT1
  obtain ⟨hp22, hp23⟩ := C.y2_p hzT hy2U hy2T hn2
  obtain ⟨hp33, hp32⟩ := C.symm.y2_p hzT hy3U hy3T hn3
  have h23 : y₂ ≠ y₃ := by
    intro e
    rw [e, hp32] at hp22
    norm_num at hp22
  have hTT : ∀ w, S.IG.Reachable t w → w = x₁ ∨ w = z := fun w hw =>
    C.T_two hT1 hn1 hn2 hn3 hy2T hy3T hnz hw
  have hYY : ∀ y, y ∈ S.U → ¬ S.IG.Reachable t y → y = y₂ ∨ y = y₃ := fun y hy hyT =>
    C.Y_two hzT hzT hn2 hn3 hy2U hy3U hp23 hp32 hy hyT
  have hnx := C.nbrs_x1 ha1 hT1 hxz hn2 hn3 hy2T hy3T hTT
  have hny2 := C.nbrs_y2 hzT hn2 hn3 hy2U hy2T h23 hp22 hYY
  have hny3 := C.symm.nbrs_y2 hzT hn3 hn2 hy3U hy3T h23.symm hp33
    (fun y hy hyT => (hYY y hy hyT).symm)
  have hnv : nbrs S.B S.v = {i₁, i₂, i₃} := C.hN
  -- the values of `f₁` and `f₂`
  have fz2 := (C.x2_p hz2 hzT hy2U hy2T).2
  obtain ⟨fx1, fx2⟩ := C.x1_vals ha1 hT1
  have fy21 := C.Y_f1 hy2U hy2T
  have fy31 := C.Y_f1 hy3U hy3T
  have fy22 : S.f i₂ y₂ = 4 := by
    rcases C.Y_thirds hy2U hy2T with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · rw [h] at hp22; norm_num at hp22
  have fy32 : S.f i₂ y₃ = 3 := by
    rcases C.Y_thirds hy3U hy3T with ⟨h, _⟩ | ⟨_, h⟩
    · rw [h] at hp32; norm_num at hp32
    · exact h
  have htbl : ∀ a : Fin 8, 10 * S.f i₁ (![S.v, z, i₂, i₃, i₁, x₁, y₂, y₃] a)
      + S.f i₂ (![S.v, z, i₂, i₃, i₁, x₁, y₂, y₃] a) = tblF a := by
    intro a
    fin_cases a
    · show 10 * S.f i₁ S.v + S.f i₂ S.v = 0
      rw [C.hP.f_v, C.hP.f_v]; rfl
    · show 10 * S.f i₁ z + S.f i₂ z = 23
      rw [hfz, fz2]; rfl
    · show 10 * S.f i₁ i₂ + S.f i₂ i₂ = 15
      rw [C.f12, C.f22]; rfl
    · show 10 * S.f i₁ i₃ + S.f i₂ i₃ = 12
      rw [C.f13, C.f23]; rfl
    · show 10 * S.f i₁ i₁ + S.f i₂ i₁ = 61
      rw [C.f11, C.f21]; rfl
    · show 10 * S.f i₁ x₁ + S.f i₂ x₁ = 42
      rw [fx1, fx2]; rfl
    · show 10 * S.f i₁ y₂ + S.f i₂ y₂ = 14
      rw [fy21, fy22]; rfl
    · show 10 * S.f i₁ y₃ + S.f i₂ y₃ = 13
      rw [fy31, fy32]; rfl
  have hinj : Function.Injective ![S.v, z, i₂, i₃, i₁, x₁, y₂, y₃] := by
    intro a b hab
    apply tblF_inj
    rw [← htbl a, ← htbl b, hab]
  refine iso_of_data S.B S.v z i₂ i₃ i₁ x₁ y₂ y₃ hinj ?_ hnv hnz hn2 hn3 hn1 hnx hny2 hny3
  intro w
  rcases S.gf_vNU w with h | h | h
  · exact Or.inl h
  · rcases C.N_cases h with e | e | e
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  · by_cases hT : S.IG.Reachable t w
    · rcases hTT w hT with e | e
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
      · exact Or.inr (Or.inl e)
    · rcases hYY w h hT with e | e
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))))

/-- Proposition 7.1: if `d = 3` and there is a matched pair, then `B ≅ F`. -/
theorem Setup.iso_F (S : Setup V) (hP : S.PotFacts) (hH : S.HarmFacts) (hs : S.Std)
    (h5 : S.Sec5Facts) (hd : S.d = 3) (hm : ∃ i j, S.Matched i j) :
    Nonempty (S.B ≃g graphF) := by
  obtain ⟨i₂, i₃, hi2, hi3, h23, hM23⟩ := hm
  obtain ⟨t, ht⟩ := h5.cross
  have hcard : S.N.card = 3 := hd
  have hlt : ({i₂, i₃} : Finset V).card < S.N.card := by
    rw [hcard, Finset.card_pair h23]; norm_num
  obtain ⟨i₁, hi1, hni⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
  obtain ⟨h12, h13⟩ := hni
  have hN : S.N = {i₁, i₂, i₃} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with e | e | e <;> rw [e] <;> assumption
    · rw [hcard, card_three h12 h13 h23]
  have sumN : ∀ g : V → ℤ, ∑ i ∈ S.N, g i = g i₁ + g i₂ + g i₃ := fun g => by
    rw [hN, sum_three g h12 h13 h23]
  have n1 : i₁ ≠ S.v := S.ne_v_of_mem_N hi1
  have n2 : i₂ ≠ S.v := S.ne_v_of_mem_N hi2
  have n3 : i₃ ≠ S.v := S.ne_v_of_mem_N hi3
  have f32 : S.f i₃ i₂ = 2 := hM23
  have f23 : S.f i₂ i₃ = 2 := by rw [hP.f_symm]; exact f32
  have u2 := hs.unit i₂ hi2
  rw [Finset.sum_erase_eq_sub hi2, sumN] at u2
  have u3 := hs.unit i₃ hi3
  rw [Finset.sum_erase_eq_sub hi3, sumN] at u3
  simp only [Setup.gf_M_eq] at u2 u3
  have b12 := (hP.f_bounds i₁ i₂ n1 (Ne.symm h12) n2).1
  have b13 := (hP.f_bounds i₁ i₃ n1 (Ne.symm h13) n3).1
  have f12 : S.f i₁ i₂ = 1 := by omega
  have f13 : S.f i₁ i₃ = 1 := by omega
  have r1 := hP.f_sum i₁ n1
  have r2 := hP.f_sum i₂ n2
  have r3 := hP.f_sum i₃ n3
  rw [sumN] at r1 r2 r3
  have f21 := hP.f_symm i₂ i₁
  have f31 := hP.f_symm i₃ i₁
  exact CfgF.iso ⟨hP, hH, h5, ht, hd, h12, h13, h23, hN, by omega, f12, f13, by omega, by omega,
    f23⟩

end Jac8

#print axioms Jac8.Setup.iso_F
