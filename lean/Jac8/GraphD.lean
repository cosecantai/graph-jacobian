/-
  Proposition 7.2: if `d = 3` and there is no matched pair, then `B ≅ D`.
-/
import Jac8.Harmonic

open Classical

namespace Jac8

variable {V : Type*} [Fintype V]

/-! ### General lemmas -/

omit [Fintype V] in
/-- A bijective labelling of the vertices of `G` by `Fin n` which matches adjacency gives an
isomorphism. -/
theorem iso_of_labelling {n : ℕ} {G : SimpleGraph V} {H : SimpleGraph (Fin n)} (φ : Fin n → V)
    (hinj : Function.Injective φ) (hsurj : Function.Surjective φ)
    (hfw : ∀ a b, H.Adj a b → G.Adj (φ a) (φ b))
    (hbw : ∀ a y, G.Adj (φ a) y → ∃ b, H.Adj a b ∧ y = φ b) : Nonempty (G ≃g H) := by
  let e : Fin n ≃ V := Equiv.ofBijective φ ⟨hinj, hsurj⟩
  have hiso : H ≃g G := by
    refine ⟨e, ?_⟩
    intro a b
    change G.Adj (φ a) (φ b) ↔ H.Adj a b
    constructor
    · intro h
      obtain ⟨b', hb', hbb⟩ := hbw a _ h
      rwa [hinj hbb]
    · exact hfw a b
  exact ⟨hiso.symm⟩

omit [Fintype V] in
/-- A walk avoiding `c` cannot leave a set all of whose outside neighbours are equal to `c`. -/
theorem walk_closed {G : SimpleGraph V} (A : V → Prop) (c : V)
    (hcl : ∀ x, A x → ∀ y, G.Adj x y → A y ∨ y = c) :
    ∀ {x w : V} (p : G.Walk x w), c ∉ p.support → A x → A w := by
  intro x w p
  induction p with
  | nil => intro _ h; exact h
  | @cons a b d h p ih =>
    intro hc ha
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hc
    rcases hcl a ha b h with hb | hb
    · exact ih hc.2 hb
    · exact (hc.2 (hb ▸ p.start_mem_support)).elim

/-- In a `2`-connected graph no set is separated from the rest by a single vertex. -/
theorem sep {G : SimpleGraph V} (two : TwoConn G) (A : V → Prop) (c : V)
    (hcl : ∀ x, A x → ∀ y, G.Adj x y → A y ∨ y = c) (x w : V) (hx : A x) (hxc : x ≠ c)
    (hw : ¬ A w) (hwc : w ≠ c) : False := by
  obtain ⟨p, hp⟩ := two.2 c x w hxc hwc
  exact hw (walk_closed A c hcl p hp hx)

omit [Fintype V] in
theorem sum_bound {s : Finset V} {g : V → ℤ} (h0 : ∑ z ∈ s, g z = 0) {a b : V} (ha : a ∈ s)
    (hb : b ∈ s) (hab : a ≠ b) (hle : ∀ z ∈ s, z ≠ a → g z ≤ 0) : 0 ≤ g a + g b := by
  have h1 := Finset.add_sum_erase s g ha
  have hb' : b ∈ s.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have h2 := Finset.add_sum_erase (s.erase a) g hb'
  have h3 : ∑ z ∈ (s.erase a).erase b, g z ≤ 0 :=
    Finset.sum_nonpos fun z hz => hle z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz))
  linarith

theorem adj3 {G : SimpleGraph V} {x a b c y : V} (hdeg : dg G x ≤ 3) (ha : G.Adj x a)
    (hb : G.Adj x b) (hc : G.Adj x c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hy : G.Adj x y) : y = a ∨ y = b ∨ y = c := by
  have hsub : ({a, b, c} : Finset V) ⊆ nbrs G x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simpa
  have hcard : ({a, b, c} : Finset V).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hdeg)
  have : y ∈ ({a, b, c} : Finset V) := by rw [heq]; simpa using hy
  simpa using this

/-- The values of `(f₁, f₂, f₃)` at the ten vertices of `D`. -/
def tabD : Fin 10 → ℤ × ℤ × ℤ :=
  ![(0, 0, 0), (4, 2, 2), (2, 4, 2), (2, 2, 4), (6, 1, 1), (1, 6, 1), (1, 1, 6),
    (3, 3, 2), (3, 2, 3), (2, 3, 3)]

theorem tabD_inj : ∀ a b : Fin 10, tabD a = tabD b → a = b := by decide

namespace Setup

variable (S : Setup V)

/-- The facts used in the proof of Proposition 7.2. -/
structure DF : Prop where
  lap_f : ∀ i, lap S.B (S.f i) = dipole i S.v
  f_v : ∀ i, S.f i S.v = 0
  deg : ∀ x, dg S.B x ≤ 3
  f_diag : ∀ i ∈ S.N, S.f i i = 6
  f_off : ∀ i ∈ S.N, ∀ j ∈ S.N, i ≠ j → S.f i j = 1
  f_ge : ∀ x ∈ S.U, ∀ j ∈ S.N, 2 ≤ S.f j x
  nonadj : ∀ i ∈ S.N, ∀ j ∈ S.N, ¬ S.B.Adj i j
  nbr_ex : ∀ i ∈ S.N, ∃ x ∈ S.U, S.B.Adj i x
  nbr_uniq : ∀ i ∈ S.N, ∀ x ∈ S.U, ∀ y ∈ S.U, S.B.Adj i x → S.B.Adj i y → x = y

/-- `N = {i, j, l}`. -/
structure Tri (i j l : V) : Prop where
  hi : i ∈ S.N
  hj : j ∈ S.N
  hl : l ∈ S.N
  ij : i ≠ j
  il : i ≠ l
  jl : j ≠ l
  mem : ∀ x ∈ S.N, x = i ∨ x = j ∨ x = l
  sum : ∀ x, x ≠ S.v → S.f i x + S.f j x + S.f l x = 8

theorem dF (hP : S.PotFacts) (h5 : S.Sec5Facts) (hd : S.d = 3)
    (hm : ∀ i j, ¬ S.Matched i j) : S.DF := by
  obtain ⟨t, ht⟩ := h5.cross
  have hreach : ∀ x ∈ S.U, S.IG.Reachable t x := by
    intro x hx
    by_contra hnr
    obtain ⟨i, j, hij, -⟩ := ht.other x hx hnr
    exact hm i j hij
  have hsc : ∀ i j, i ≠ j → ¬ S.SameClass i j := by
    intro i j hij h
    rcases h with h | h
    · exact hij h
    · exact hm i j h
  refine ⟨hP.lap_f, hP.f_v, fun x => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := S.hmax x
    have h2 : dg S.B S.v = 3 := hd
    omega
  · intro i hi
    have h1 := h5.M_diag i hi
    rw [if_neg (fun ⟨j, hj⟩ => hm i j hj), hd] at h1
    have h' : S.f i i = S.M i i := rfl
    rw [h', h1]
    norm_num
  · intro i hi j hj hij
    have h1 := h5.M_off j hj i hi (Ne.symm hij)
    rw [if_neg (hm j i)] at h1
    exact h1
  · intro x hx j hj
    apply h5.f_ge_two x hx j hj
    obtain ⟨y, hy, hadj⟩ := ht.touches_all j hj
    exact ⟨y, (hreach x hx).symm.trans hy, hadj⟩
  · intro i hi j hj hadj
    by_cases hij : i = j
    · subst hij
      exact S.B.loopless.irrefl _ hadj
    · exact h5.nonadj i hi j hj (hsc i j hij) hadj
  · intro i hi
    obtain ⟨x, ⟨hx, hr⟩, -⟩ := ht.nbr_unique i hi
    exact ⟨x, S.reach_mem_U ht.mem hr, hx⟩
  · intro i hi x hx y hy hax hay
    obtain ⟨z, -, hz⟩ := ht.nbr_unique i hi
    rw [hz x ⟨hax, hreach x hx⟩, hz y ⟨hay, hreach y hy⟩]

theorem exists_tri (hP : S.PotFacts) (hd : S.d = 3) : ∃ i j l, S.Tri i j l := by
  have hc : S.N.card = 3 := hd
  obtain ⟨i, j, l, hij, hil, hjl, hN⟩ := Finset.card_eq_three.1 hc
  have hmem : ∀ x, x ∈ S.N ↔ x = i ∨ x = j ∨ x = l := by
    intro x
    rw [hN]
    simp
  refine ⟨i, j, l, (hmem i).2 (Or.inl rfl), (hmem j).2 (Or.inr (Or.inl rfl)),
    (hmem l).2 (Or.inr (Or.inr rfl)), hij, hil, hjl, fun x hx => (hmem x).1 hx, ?_⟩
  intro x hx
  have h1 := hP.f_sum x hx
  rw [hN, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at h1
  · linarith
  · simpa using hjl
  · simp [hij, hil]

variable {S}

namespace DF

theorem harm (D : S.DF) {a x : V} (ha : a ∈ S.N) (hx : x ∈ S.U) :
    ∑ y ∈ nbrs S.B x, (S.f a x - S.f a y) = 0 := by
  have h := congrFun (D.lap_f a) x
  rw [lap_apply, dipole_apply, if_neg (S.ne_of_mem_U_of_mem_N hx ha),
    if_neg (S.mem_U.1 hx).1] at h
  simpa using h

theorem nbr_N (D : S.DF) {i y : V} (hi : i ∈ S.N) (h : S.B.Adj i y) : y = S.v ∨ y ∈ S.U := by
  by_cases hy : y = S.v
  · exact Or.inl hy
  · right
    rw [S.mem_U]
    exact ⟨hy, fun h' => D.nonadj i hi y (S.mem_N.2 h') h⟩

theorem nbr_N' (D : S.DF) {i x y : V} (hi : i ∈ S.N) (hx : x ∈ S.U) (h : S.B.Adj i x)
    (hy : S.B.Adj i y) : y = S.v ∨ y = x := by
  rcases D.nbr_N hi hy with hv | hu
  · exact Or.inl hv
  · exact Or.inr (D.nbr_uniq i hi y hu x hx hy h)

theorem nbrs_N (D : S.DF) {i x : V} (hi : i ∈ S.N) (hx : x ∈ S.U) (h : S.B.Adj i x) :
    nbrs S.B i = {S.v, x} := by
  ext y
  simp only [mem_nbrs, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact D.nbr_N' hi hx h
  · rintro (rfl | rfl)
    · exact (S.mem_N.1 hi).symm
    · exact h

/-- The values at the neighbour `x_i` of `i`: type `V_i`. -/
theorem val_x (D : S.DF) {i x : V} (hi : i ∈ S.N) (hx : x ∈ S.U) (h : S.B.Adj i x) :
    S.f i x = 4 ∧ ∀ a ∈ S.N, a ≠ i → S.f a x = 2 := by
  have hnb := D.nbrs_N hi hx h
  have hvx : S.v ≠ x := fun e => (S.mem_U.1 hx).1 e.symm
  have key : ∀ a, (S.f a i - S.f a S.v) + (S.f a i - S.f a x) = dipole a S.v i := by
    intro a
    have h1 := congrFun (D.lap_f a) i
    rw [lap_apply, hnb, Finset.sum_pair hvx] at h1
    exact h1
  have hiv := S.ne_v_of_mem_N hi
  constructor
  · have h1 := key i
    rw [dipole_apply, if_pos rfl, if_neg hiv, D.f_v, D.f_diag i hi] at h1
    linarith
  · intro a ha hai
    have h1 := key a
    rw [dipole_apply, if_neg (Ne.symm hai), if_neg hiv, D.f_v, D.f_off a ha i hi hai] at h1
    linarith

/-- A neighbour of `x_i` is `i` or lies in the interior. -/
theorem nbr_x (D : S.DF) {i x y : V} (hi : i ∈ S.N) (hx : x ∈ S.U) (h : S.B.Adj i x)
    (hy : S.B.Adj x y) : y = i ∨ y ∈ S.U := by
  rcases S.nbr_of_U hx hy with hyN | hyU
  · left
    by_contra hne
    have h4 := (D.val_x hyN hx hy.symm).1
    have h2 := (D.val_x hi hx h).2 y hyN hne
    omega
  · exact Or.inr hyU

end DF

namespace Tri

variable {i j l : V}

theorem rot (T : S.Tri i j l) : S.Tri j l i :=
  ⟨T.hj, T.hl, T.hi, T.jl, T.ij.symm, T.il.symm,
    fun x hx => by have := T.mem x hx; tauto, fun x hx => by have := T.sum x hx; linarith⟩

theorem swap (T : S.Tri i j l) : S.Tri i l j :=
  ⟨T.hi, T.hl, T.hj, T.il, T.ij, T.jl.symm,
    fun x hx => by have := T.mem x hx; tauto, fun x hx => by have := T.sum x hx; linarith⟩

theorem vals (T : S.Tri i j l) (D : S.DF) {x : V} (hx : x ∈ S.U) :
    2 ≤ S.f i x ∧ 2 ≤ S.f j x ∧ 2 ≤ S.f l x ∧ S.f i x + S.f j x + S.f l x = 8 :=
  ⟨D.f_ge x hx i T.hi, D.f_ge x hx j T.hj, D.f_ge x hx l T.hl, T.sum x (S.mem_U.1 hx).1⟩

/-- The vertex `x_i` is the only vertex of type `V_i`. -/
theorem uniq_V (T : S.Tri i j l) (D : S.DF) {xi x : V} (hxi : xi ∈ S.U) (hadj : S.B.Adj i xi)
    (hx : x ∈ S.U) (h4 : S.f i x = 4) : x = xi := by
  by_contra hne
  refine sep S.two (fun z => z ∈ S.U ∧ S.f i z = 4 ∧ z ≠ xi) xi ?_ x S.v ⟨hx, h4, hne⟩ hne
    (fun h => (S.mem_U.1 h.1).1 rfl) (fun e => (S.mem_U.1 hxi).1 e.symm)
  rintro z ⟨hz, hz4, hzne⟩ y hy
  have hU : ∀ w, S.B.Adj z w → w ∈ S.U := by
    intro w hw
    rcases S.nbr_of_U hz hw with hwN | hwU
    · exfalso
      by_cases hwi : w = i
      · rw [hwi] at hw
        exact hzne (D.nbr_uniq i T.hi z hz xi hxi hw.symm hadj)
      · have := (D.val_x hwN hz hw.symm).2 i T.hi (Ne.symm hwi)
        omega
    · exact hwU
  have hall : ∀ w ∈ nbrs S.B z, S.f i z - S.f i w = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg ?_).1 (D.harm T.hi hz)
    intro w hw
    have := T.vals D (hU w (mem_nbrs.1 hw))
    omega
  have hy4 := hall y (mem_nbrs.2 hy)
  by_cases hyx : y = xi
  · exact Or.inr hyx
  · exact Or.inl ⟨hU y hy, by omega, hyx⟩

/-- Neighbours of a vertex of type `U_ij`. -/
theorem nbr_U (T : S.Tri i j l) (D : S.DF) {x : V} (hx : x ∈ S.U) (hi3 : S.f i x = 3)
    (hj3 : S.f j x = 3) : ∀ y, S.B.Adj x y → y ∈ S.U ∧ S.f l y = 2 := by
  have hl2 : S.f l x = 2 := by have := T.sum x (S.mem_U.1 hx).1; omega
  have hU : ∀ y, S.B.Adj x y → y ∈ S.U := by
    intro y hy
    rcases S.nbr_of_U hx hy with hyN | hyU
    · exfalso
      have h4 := (D.val_x hyN hx hy.symm).1
      rcases T.mem y hyN with e | e | e <;> rw [e] at h4 <;> omega
    · exact hyU
  have hall : ∀ w ∈ nbrs S.B x, S.f l x - S.f l w = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonpos ?_).1 (D.harm T.hl hx)
    intro w hw
    have := D.f_ge w (hU w (mem_nbrs.1 hw)) l T.hl
    omega
  intro y hy
  exact ⟨hU y hy, by have := hall y (mem_nbrs.2 hy); omega⟩

/-- The vertex `x_i` has a neighbour of type `U_ij`. -/
theorem exists_m (T : S.Tri i j l) (D : S.DF) {x : V} (hx : x ∈ S.U) (h : S.B.Adj i x) :
    ∃ m ∈ S.U, S.B.Adj x m ∧ S.f i m = 3 ∧ S.f j m = 3 ∧ S.f l m = 2 := by
  have hvx := D.val_x T.hi hx h
  have hj2 : S.f j x = 2 := hvx.2 j T.hj T.ij.symm
  have hsum := D.harm T.hj hx
  have hi_mem : i ∈ nbrs S.B x := mem_nbrs.2 h.symm
  have hfi : S.f j i = 1 := D.f_off j T.hj i T.hi T.ij.symm
  have hrest : ∀ z ∈ nbrs S.B x, z ≠ i → S.f j x - S.f j z ≤ 0 := by
    intro z hz hzi
    rcases D.nbr_x T.hi hx h (mem_nbrs.1 hz) with e | hzU
    · exact absurd e hzi
    · have := D.f_ge z hzU j T.hj
      omega
  have hex : ∃ y ∈ nbrs S.B x, S.f j x - S.f j y < 0 := by
    by_contra hcon
    push Not at hcon
    have : 0 < ∑ y ∈ nbrs S.B x, (S.f j x - S.f j y) :=
      Finset.sum_pos' (fun y hy => hcon y hy) ⟨i, hi_mem, by omega⟩
    omega
  obtain ⟨y, hy, hylt⟩ := hex
  have hyi : y ≠ i := by
    intro e
    rw [e] at hylt
    omega
  have hyU : y ∈ S.U := (D.nbr_x T.hi hx h (mem_nbrs.1 hy)).resolve_left hyi
  have hb := sum_bound hsum hi_mem hy (Ne.symm hyi) hrest
  have hv := T.vals D hyU
  have hj3 : S.f j y = 3 := by omega
  have hl : S.f l y = 2 := by
    by_contra hl2
    have hl3 : S.f l y = 3 := by omega
    have := (T.rot.nbr_U D hyU hj3 hl3 x (mem_nbrs.1 hy).symm).2
    have := hvx.1
    omega
  exact ⟨y, hyU, mem_nbrs.1 hy, by omega, hj3, hl⟩

/-- A neighbour of `x_i` of type `U_ij` is adjacent to `x_j`. -/
theorem m_adj (T : S.Tri i j l) (D : S.DF) {xi xj m : V} (hxi : xi ∈ S.U) (hi : S.B.Adj i xi)
    (hxj : xj ∈ S.U) (hj : S.B.Adj j xj) (hm : m ∈ S.U) (hm1 : S.f i m = 3)
    (hm2 : S.f j m = 3) (hadj : S.B.Adj xi m) : S.B.Adj m xj := by
  have hnb := T.nbr_U D hm hm1 hm2
  have hsum := D.harm T.hi hm
  have h4 := (D.val_x T.hi hxi hi).1
  have hex : ∃ y ∈ nbrs S.B m, 0 < S.f i m - S.f i y := by
    by_contra hcon
    push Not at hcon
    have : ∑ y ∈ nbrs S.B m, (S.f i m - S.f i y) < 0 :=
      Finset.sum_neg' (fun y hy => hcon y hy) ⟨xi, mem_nbrs.2 hadj.symm, by omega⟩
    omega
  obtain ⟨y, hy, hlt⟩ := hex
  obtain ⟨hyU, hyl⟩ := hnb y (mem_nbrs.1 hy)
  have hv := T.vals D hyU
  have hy4 : S.f j y = 4 := by omega
  have e := T.rot.uniq_V D hxj hj hyU hy4
  rw [← e]
  exact mem_nbrs.1 hy

/-- There is only one vertex of type `U_ij`. -/
theorem uniq_m (T : S.Tri i j l) (D : S.DF) {xi xj m : V} (hxi : xi ∈ S.U) (hi : S.B.Adj i xi)
    (hxj : xj ∈ S.U) (hj : S.B.Adj j xj) (hm : m ∈ S.U)
    (hni : ∀ y, S.B.Adj xi y → y ∈ S.U → S.f j y = 3 → y = m)
    (hnj : ∀ y, S.B.Adj xj y → y ∈ S.U → S.f i y = 3 → y = m)
    {z : V} (hz : z ∈ S.U) (hz1 : S.f i z = 3) (hz2 : S.f j z = 3) : z = m := by
  by_contra hne
  refine sep S.two (fun z => z ∈ S.U ∧ S.f i z = 3 ∧ S.f j z = 3 ∧ z ≠ m) m ?_ z S.v
    ⟨hz, hz1, hz2, hne⟩ hne (fun h => (S.mem_U.1 h.1).1 rfl) (fun e => (S.mem_U.1 hm).1 e.symm)
  rintro w ⟨hw, hw1, hw2, hwm⟩ y hy
  obtain ⟨hyU, hyl⟩ := T.nbr_U D hw hw1 hw2 y hy
  have hv := T.vals D hyU
  by_cases hym : y = m
  · exact Or.inr hym
  · left
    have h1 : S.f i y ≠ 4 := by
      intro h4
      have e := T.uniq_V D hxi hi hyU h4
      rw [e] at hy
      exact hwm (hni w hy.symm hw hw2)
    have h2 : S.f j y ≠ 4 := by
      intro h4
      have e := T.rot.uniq_V D hxj hj hyU h4
      rw [e] at hy
      exact hwm (hnj w hy.symm hw hw1)
    exact ⟨hyU, by omega, by omega, hym⟩

/-- The neighbours of the vertex of type `U_ij`. -/
theorem nbr_m (T : S.Tri i j l) (D : S.DF) {xi xj m : V} (hxi : xi ∈ S.U) (hi : S.B.Adj i xi)
    (hxj : xj ∈ S.U) (hj : S.B.Adj j xj) (hm : m ∈ S.U) (hm1 : S.f i m = 3)
    (hm2 : S.f j m = 3) (huniq : ∀ z ∈ S.U, S.f i z = 3 → S.f j z = 3 → z = m) {y : V}
    (hy : S.B.Adj m y) : y = xi ∨ y = xj := by
  obtain ⟨hyU, hyl⟩ := T.nbr_U D hm hm1 hm2 y hy
  have hv := T.vals D hyU
  by_cases h4 : S.f i y = 4
  · exact Or.inl (T.uniq_V D hxi hi hyU h4)
  · by_cases h4' : S.f j y = 4
    · exact Or.inr (T.rot.uniq_V D hxj hj hyU h4')
    · exfalso
      have e := huniq y hyU (by omega) (by omega)
      exact S.B.ne_of_adj hy e.symm

end Tri

/-- Proposition 7.2. -/
theorem iso_D (S : Setup V) (hP : S.PotFacts) (hH : S.HarmFacts) (hs : S.Std)
    (h5 : S.Sec5Facts) (hd : S.d = 3) (hm : ∀ i j, ¬ S.Matched i j) :
    Nonempty (S.B ≃g graphD) := by
  have D := S.dF hP h5 hd hm
  obtain ⟨i, j, l, T⟩ := S.exists_tri hP hd
  obtain ⟨xi, hxi, hai⟩ := D.nbr_ex i T.hi
  obtain ⟨xj, hxj, haj⟩ := D.nbr_ex j T.hj
  obtain ⟨xl, hxl, hal⟩ := D.nbr_ex l T.hl
  obtain ⟨m1, hm1U, hm1a, hm1i, hm1j, hm1l⟩ := T.exists_m D hxi hai
  obtain ⟨m2, hm2U, hm2a, hm2i, hm2l, hm2j⟩ := T.swap.exists_m D hxi hai
  obtain ⟨m3, hm3U, hm3a, hm3j, hm3l, hm3i⟩ := T.rot.exists_m D hxj haj
  have hm1b : S.B.Adj m1 xj := T.m_adj D hxi hai hxj haj hm1U hm1i hm1j hm1a
  have hm2b : S.B.Adj m2 xl := T.swap.m_adj D hxi hai hxl hal hm2U hm2i hm2l hm2a
  have hm3b : S.B.Adj m3 xl := T.rot.m_adj D hxj haj hxl hal hm3U hm3j hm3l hm3a
  -- the values of `f` at the ten vertices
  obtain ⟨vii, hvi⟩ := D.val_x T.hi hxi hai
  obtain ⟨vjj, hvj⟩ := D.val_x T.hj hxj haj
  obtain ⟨vll, hvl⟩ := D.val_x T.hl hxl hal
  have vij := hvi j T.hj T.ij.symm
  have vil := hvi l T.hl T.il.symm
  have vji := hvj i T.hi T.ij
  have vjl := hvj l T.hl T.jl.symm
  have vli := hvl i T.hi T.il
  have vlj := hvl j T.hj T.jl
  have iU := S.not_mem_U_of_mem_N T.hi
  have jU := S.not_mem_U_of_mem_N T.hj
  have lU := S.not_mem_U_of_mem_N T.hl
  -- the neighbourhoods
  have nv : ∀ y, S.B.Adj S.v y → y = i ∨ y = j ∨ y = l := fun y hy => T.mem y (S.mem_N.2 hy)
  have ni : ∀ y, S.B.Adj i y → y = S.v ∨ y = xi := fun y hy => D.nbr_N' T.hi hxi hai hy
  have nj : ∀ y, S.B.Adj j y → y = S.v ∨ y = xj := fun y hy => D.nbr_N' T.hj hxj haj hy
  have nl : ∀ y, S.B.Adj l y → y = S.v ∨ y = xl := fun y hy => D.nbr_N' T.hl hxl hal hy
  have nxi : ∀ y, S.B.Adj xi y → y = i ∨ y = m1 ∨ y = m2 := fun y hy =>
    adj3 (D.deg xi) hai.symm hm1a hm2a (fun e => iU (e ▸ hm1U)) (fun e => iU (e ▸ hm2U))
      (fun e => by rw [e] at hm1j; omega) hy
  have nxj : ∀ y, S.B.Adj xj y → y = j ∨ y = m1 ∨ y = m3 := fun y hy =>
    adj3 (D.deg xj) haj.symm hm1b.symm hm3a (fun e => jU (e ▸ hm1U)) (fun e => jU (e ▸ hm3U))
      (fun e => by rw [e] at hm1i; omega) hy
  have nxl : ∀ y, S.B.Adj xl y → y = l ∨ y = m2 ∨ y = m3 := fun y hy =>
    adj3 (D.deg xl) hal.symm hm2b.symm hm3b.symm (fun e => lU (e ▸ hm2U))
      (fun e => lU (e ▸ hm3U)) (fun e => by rw [e] at hm2i; omega) hy
  -- uniqueness of the vertices of type `U`
  have hu1 : ∀ z ∈ S.U, S.f i z = 3 → S.f j z = 3 → z = m1 := by
    intro z hz h1 h2
    refine T.uniq_m D hxi hai hxj haj hm1U ?_ ?_ hz h1 h2
    · intro y hy hyU h3
      rcases nxi y hy with e | e | e
      · exact (iU (e ▸ hyU)).elim
      · exact e
      · rw [e] at h3; omega
    · intro y hy hyU h3
      rcases nxj y hy with e | e | e
      · exact (jU (e ▸ hyU)).elim
      · exact e
      · rw [e] at h3; omega
  have hu2 : ∀ z ∈ S.U, S.f i z = 3 → S.f l z = 3 → z = m2 := by
    intro z hz h1 h2
    refine T.swap.uniq_m D hxi hai hxl hal hm2U ?_ ?_ hz h1 h2
    · intro y hy hyU h3
      rcases nxi y hy with e | e | e
      · exact (iU (e ▸ hyU)).elim
      · rw [e] at h3; omega
      · exact e
    · intro y hy hyU h3
      rcases nxl y hy with e | e | e
      · exact (lU (e ▸ hyU)).elim
      · exact e
      · rw [e] at h3; omega
  have hu3 : ∀ z ∈ S.U, S.f j z = 3 → S.f l z = 3 → z = m3 := by
    intro z hz h1 h2
    refine T.rot.uniq_m D hxj haj hxl hal hm3U ?_ ?_ hz h1 h2
    · intro y hy hyU h3
      rcases nxj y hy with e | e | e
      · exact (jU (e ▸ hyU)).elim
      · rw [e] at h3; omega
      · exact e
    · intro y hy hyU h3
      rcases nxl y hy with e | e | e
      · exact (lU (e ▸ hyU)).elim
      · rw [e] at h3; omega
      · exact e
  have nm1 : ∀ y, S.B.Adj m1 y → y = xi ∨ y = xj := fun y hy =>
    T.nbr_m D hxi hai hxj haj hm1U hm1i hm1j hu1 hy
  have nm2 : ∀ y, S.B.Adj m2 y → y = xi ∨ y = xl := fun y hy =>
    T.swap.nbr_m D hxi hai hxl hal hm2U hm2i hm2l hu2 hy
  have nm3 : ∀ y, S.B.Adj m3 y → y = xj ∨ y = xl := fun y hy =>
    T.rot.nbr_m D hxj haj hxl hal hm3U hm3j hm3l hu3 hy
  have hvadj : ∀ {a : V}, a ∈ S.N → S.B.Adj S.v a := fun ha => S.mem_N.1 ha
  -- the labelling
  refine iso_of_labelling ![S.v, xi, xj, xl, i, j, l, m1, m2, m3] ?_ ?_ ?_ ?_
  · -- injective
    have hF : ∀ a : Fin 10, (S.f i (![S.v, xi, xj, xl, i, j, l, m1, m2, m3] a),
        S.f j (![S.v, xi, xj, xl, i, j, l, m1, m2, m3] a),
        S.f l (![S.v, xi, xj, xl, i, j, l, m1, m2, m3] a)) = tabD a := by
      intro a
      fin_cases a
      · exact Prod.ext (D.f_v i) (Prod.ext (D.f_v j) (D.f_v l))
      · exact Prod.ext vii (Prod.ext vij vil)
      · exact Prod.ext vji (Prod.ext vjj vjl)
      · exact Prod.ext vli (Prod.ext vlj vll)
      · exact Prod.ext (D.f_diag i T.hi) (Prod.ext (D.f_off j T.hj i T.hi T.ij.symm)
          (D.f_off l T.hl i T.hi T.il.symm))
      · exact Prod.ext (D.f_off i T.hi j T.hj T.ij) (Prod.ext (D.f_diag j T.hj)
          (D.f_off l T.hl j T.hj T.jl.symm))
      · exact Prod.ext (D.f_off i T.hi l T.hl T.il) (Prod.ext (D.f_off j T.hj l T.hl T.jl)
          (D.f_diag l T.hl))
      · exact Prod.ext hm1i (Prod.ext hm1j hm1l)
      · exact Prod.ext hm2i (Prod.ext hm2j hm2l)
      · exact Prod.ext hm3i (Prod.ext hm3j hm3l)
    intro a b hab
    apply tabD_inj
    rw [← hF a, ← hF b, hab]
  · -- surjective
    intro y
    by_cases hyv : y = S.v
    · exact ⟨0, hyv.symm⟩
    by_cases hyN : S.B.Adj S.v y
    · rcases nv y hyN with e | e | e
      · exact ⟨4, e.symm⟩
      · exact ⟨5, e.symm⟩
      · exact ⟨6, e.symm⟩
    have hyU : y ∈ S.U := S.mem_U.2 ⟨hyv, hyN⟩
    have hv := T.vals D hyU
    by_cases h1 : S.f i y = 4
    · exact ⟨1, (T.uniq_V D hxi hai hyU h1).symm⟩
    by_cases h2 : S.f j y = 4
    · exact ⟨2, (T.rot.uniq_V D hxj haj hyU h2).symm⟩
    by_cases h3 : S.f l y = 4
    · exact ⟨3, (T.rot.rot.uniq_V D hxl hal hyU h3).symm⟩
    by_cases h4 : S.f l y = 2
    · exact ⟨7, (hu1 y hyU (by omega) (by omega)).symm⟩
    by_cases h5 : S.f j y = 2
    · exact ⟨8, (hu2 y hyU (by omega) (by omega)).symm⟩
    · exact ⟨9, (hu3 y hyU (by omega) (by omega)).symm⟩
  · -- edges of `D` are edges of `B`
    have hE : ∀ e ∈ edgesD, S.B.Adj (![S.v, xi, xj, xl, i, j, l, m1, m2, m3] e.1)
        (![S.v, xi, xj, xl, i, j, l, m1, m2, m3] e.2) := by
      intro e he
      simp only [edgesD, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hvadj T.hi, hai, hvadj T.hj, haj, hvadj T.hl, hal, hm1a, hm1b, hm2a, hm2b,
        hm3a, hm3b]
    intro a b hab
    rcases hab with h | h
    · exact hE (a, b) h
    · exact (hE (b, a) h).symm
  · -- neighbourhoods
    intro a
    fin_cases a
    · intro y hy
      rcases nv y hy with e | e | e
      exacts [⟨4, by decide, e⟩, ⟨5, by decide, e⟩, ⟨6, by decide, e⟩]
    · intro y hy
      rcases nxi y hy with e | e | e
      exacts [⟨4, by decide, e⟩, ⟨7, by decide, e⟩, ⟨8, by decide, e⟩]
    · intro y hy
      rcases nxj y hy with e | e | e
      exacts [⟨5, by decide, e⟩, ⟨7, by decide, e⟩, ⟨9, by decide, e⟩]
    · intro y hy
      rcases nxl y hy with e | e | e
      exacts [⟨6, by decide, e⟩, ⟨8, by decide, e⟩, ⟨9, by decide, e⟩]
    · intro y hy
      rcases ni y hy with e | e
      exacts [⟨0, by decide, e⟩, ⟨1, by decide, e⟩]
    · intro y hy
      rcases nj y hy with e | e
      exacts [⟨0, by decide, e⟩, ⟨2, by decide, e⟩]
    · intro y hy
      rcases nl y hy with e | e
      exacts [⟨0, by decide, e⟩, ⟨3, by decide, e⟩]
    · intro y hy
      rcases nm1 y hy with e | e
      exacts [⟨1, by decide, e⟩, ⟨2, by decide, e⟩]
    · intro y hy
      rcases nm2 y hy with e | e
      exacts [⟨1, by decide, e⟩, ⟨3, by decide, e⟩]
    · intro y hy
      rcases nm3 y hy with e | e
      exacts [⟨2, by decide, e⟩, ⟨3, by decide, e⟩]

end Setup

end Jac8

#print axioms Jac8.Setup.iso_D
