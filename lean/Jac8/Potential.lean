/-
  Section 4: integral potentials at a vertex of maximum degree.
  Lemma 4.1 (`lem:f`), Lemma 4.2 (`lem:deg`) and "every component touches two boundary vertices".
-/
import Jac8.Defs

namespace Jac8

open Classical

variable {V : Type*} [Fintype V]

/-! ### Laplacian basics -/

theorem sum_nbrs_swap (G : SimpleGraph V) (F : V → V → ℤ) :
    ∑ x, ∑ y ∈ nbrs G x, F x y = ∑ x, ∑ y ∈ nbrs G x, F y x := by
  unfold nbrs
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : G.Adj x y
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]

theorem lap_selfadj (G : SimpleGraph V) (a b : V → ℤ) :
    ∑ x, a x * lap G b x = ∑ x, b x * lap G a x := by
  have e1 : ∑ x, a x * lap G b x = ∑ x, ∑ y ∈ nbrs G x, a x * (b x - b y) :=
    Finset.sum_congr rfl fun x _ => by rw [lap_apply, Finset.mul_sum]
  have e2 : ∑ x, b x * lap G a x = ∑ x, ∑ y ∈ nbrs G x, b x * (a x - a y) :=
    Finset.sum_congr rfl fun x _ => by rw [lap_apply, Finset.mul_sum]
  have h := sum_nbrs_swap G (fun x y => b x * a y)
  have e3 : ∑ x, ∑ y ∈ nbrs G x, a x * (b x - b y) - ∑ x, ∑ y ∈ nbrs G x, b x * (a x - a y)
      = ∑ x, ∑ y ∈ nbrs G x, b x * a y - ∑ x, ∑ y ∈ nbrs G x, b y * a x := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e1, e2]
  linarith

theorem lap_energy (G : SimpleGraph V) (z : V → ℤ) :
    ∑ x, ∑ y ∈ nbrs G x, (z x - z y) ^ 2 = 2 * ∑ x, z x * lap G z x := by
  have e1 : ∑ x, z x * lap G z x = ∑ x, ∑ y ∈ nbrs G x, z x * (z x - z y) :=
    Finset.sum_congr rfl fun x _ => by rw [lap_apply, Finset.mul_sum]
  have h := sum_nbrs_swap G (fun x y => z x * (z x - z y))
  have e3 : ∑ x, ∑ y ∈ nbrs G x, (z x - z y) ^ 2
      = ∑ x, ∑ y ∈ nbrs G x, z x * (z x - z y) + ∑ x, ∑ y ∈ nbrs G x, z y * (z y - z x) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e1]
  linarith

theorem TwoConn.conn {G : SimpleGraph V} (h : TwoConn G) (x y : V) : G.Reachable x y := by
  obtain ⟨h3, hw⟩ := h
  by_cases hxy : x = y
  · subst hxy; exact SimpleGraph.Reachable.refl _
  · have hex : ∃ v, v ∉ ({x, y} : Finset V) := by
      by_contra hc
      push Not at hc
      have h1 : (Finset.univ : Finset V) ⊆ {x, y} := fun v _ => hc v
      have h2 := Finset.card_le_card h1
      have h3 := Finset.card_le_two (a := x) (b := y)
      rw [Finset.card_univ] at h2
      omega
    obtain ⟨v, hv⟩ := hex
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    obtain ⟨p, _⟩ := hw v x y (Ne.symm hv.1) (Ne.symm hv.2)
    exact ⟨p⟩

theorem TwoConn.exists_third {G : SimpleGraph V} (h : TwoConn G) (x y : V) :
    ∃ v, v ≠ x ∧ v ≠ y := by
  by_contra hc
  push Not at hc
  have h1 : (Finset.univ : Finset V) ⊆ {x, y} := fun v _ => by
    by_cases hvx : v = x
    · simp [hvx]
    · simp [hc v hvx]
  have h2 := Finset.card_le_card h1
  have h3 := Finset.card_le_two (a := x) (b := y)
  have h4 := h.1
  rw [Finset.card_univ] at h2
  omega

theorem lap_ker {G : SimpleGraph V} (hc : ∀ x y, G.Reachable x y) (z : V → ℤ)
    (hz : lap G z = 0) (x y : V) : z x = z y := by
  have he := lap_energy G z
  rw [hz] at he
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at he
  have hadj : ∀ a b, G.Adj a b → z a = z b := by
    intro a b hab
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg (z x - z y))).1 he a (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y _ => sq_nonneg (z a - z y))).1 h1 b (mem_nbrs.2 hab)
    have h3 := (pow_eq_zero_iff (two_ne_zero)).1 h2
    linarith
  obtain ⟨p⟩ := hc x y
  induction p with
  | nil => rfl
  | cons h p ih => exact (hadj _ _ h).trans ih

theorem pot_spec {G : SimpleGraph V} (hp : Pot8 G) (i v : V) :
    lap G (pot G i v) = dipole i v ∧ pot G i v v = 0 := by
  have h : ∃ z : V → ℤ, lap G z = dipole i v ∧ z v = 0 := by
    obtain ⟨z, hz⟩ := hp i v
    refine ⟨fun x => z x - z v, ?_, by simp⟩
    rw [← hz]
    funext x
    simp only [lap_apply]
    exact Finset.sum_congr rfl fun y _ => by ring
  unfold pot
  rw [dite_eq_left h]
  exact h.choose_spec

theorem sum_mul_dipole (a : V → ℤ) (p q : V) :
    ∑ x, a x * dipole p q x = 8 * a p - 8 * a q := by
  simp only [dipole, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

/-! ### The maximum principle -/

theorem lap_nonneg_of_max (G : SimpleGraph V) (z : V → ℤ) (x : V) (hmax : ∀ y, z y ≤ z x) :
    0 ≤ lap G z x := by
  rw [lap_apply]
  exact Finset.sum_nonneg fun y _ => by linarith [hmax y]

theorem nbr_max (G : SimpleGraph V) (z : V → ℤ) (x : V) (hmax : ∀ y, z y ≤ z x)
    (hl : lap G z x ≤ 0) (y : V) (hxy : G.Adj x y) : z y = z x := by
  rw [lap_apply] at hl
  have h0 : ∑ y ∈ nbrs G x, (z x - z y) = 0 :=
    le_antisymm hl (Finset.sum_nonneg fun y _ => by linarith [hmax y])
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => by linarith [hmax y])).1 h0 y (mem_nbrs.2 hxy)
  linarith

theorem walk_max (G : SimpleGraph V) (z : V → ℤ) : ∀ {x w : V} (p : G.Walk x w),
    (∀ y, z y ≤ z x) → (∀ y ∈ p.support, y ≠ w → lap G z y ≤ 0) → z w = z x := by
  intro x w p
  induction p with
  | nil => intros; rfl
  | @cons a b c h p ih =>
    intro hmax hl
    by_cases hac : a = c
    · rw [hac]
    · have hb : z b = z a := nbr_max G z a hmax (hl a (by simp) hac) b h
      have h2 := ih (fun y => by rw [hb]; exact hmax y)
        (fun y hy hyc => hl y (by simp [hy]) hyc)
      rw [h2, hb]

theorem strict_max {G : SimpleGraph V} (two : TwoConn G) (z : V → ℤ) (p q : V) (hpq : p ≠ q)
    (hz : lap G z = dipole p q) (x : V) (hx : x ≠ p) : z x < z p := by
  have hq : lap G z q = -8 := by rw [hz]; simp [dipole, hpq.symm]
  have hoff : ∀ y, y ≠ p → y ≠ q → lap G z y = 0 := by
    intro y h1 h2; rw [hz]; simp [dipole, h1, h2]
  have A : ∀ x, x ≠ p → ¬ ∀ y, z y ≤ z x := by
    intro x hx hmax
    have hzq : z q = z x := by
      by_cases hxq : x = q
      · rw [hxq]
      · obtain ⟨w, hw⟩ := two.2 p x q hx hpq.symm
        refine walk_max G z w hmax fun y hy hyq => ?_
        have hyp : y ≠ p := fun h => hw (h ▸ hy)
        rw [hoff y hyp hyq]
    have h1 := lap_nonneg_of_max G z q (fun y => by rw [hzq]; exact hmax y)
    omega
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image Finset.univ z ⟨p, Finset.mem_univ _⟩
  have hx₀' : ∀ y, z y ≤ z x₀ := fun y => hx₀ y (Finset.mem_univ _)
  have hxp : x₀ = p := by
    by_contra h
    exact A x₀ h hx₀'
  subst hxp
  by_contra hlt
  exact A x hx fun y => le_trans (hx₀' y) (not_lt.1 hlt)

/-! ### Lemma 4.1 -/

namespace Setup

variable (S : Setup V)

theorem lap_f (i : V) : lap S.B (S.f i) = dipole i S.v := (pot_spec S.pot8 i S.v).1

theorem f_v (i : V) : S.f i S.v = 0 := (pot_spec S.pot8 i S.v).2

theorem f_symm (i j : V) : S.f i j = S.f j i := by
  have h := lap_selfadj S.B (S.f i) (S.f j)
  rw [S.lap_f, S.lap_f, sum_mul_dipole, sum_mul_dipole, S.f_v, S.f_v] at h
  omega

theorem f_bounds (i x : V) (hi : i ≠ S.v) (hxi : x ≠ i) (hxv : x ≠ S.v) :
    1 ≤ S.f i x ∧ S.f i x ≤ S.f i i - 1 := by
  have h1 := strict_max S.two (S.f i) i S.v hi (S.lap_f i) x hxi
  have hneg : lap S.B (-(S.f i)) = dipole S.v i := by
    rw [map_neg, S.lap_f]; funext y; simp [dipole]
  have h2 := strict_max S.two (-(S.f i)) S.v i hi.symm hneg x hxv
  simp only [Pi.neg_apply, S.f_v] at h2
  omega

theorem f_sum (x : V) (hx : x ≠ S.v) : ∑ j ∈ S.N, S.f j x = 8 := by
  set h : V → ℤ := fun y => if y = S.v then 0 else 8 with hdef
  have hlh : ∀ y, lap S.B h y
      = (if S.B.Adj S.v y then 8 else 0) - (if y = S.v then 8 * (S.d : ℤ) else 0) := by
    intro y
    rw [lap_apply]
    by_cases hy : y = S.v
    · have hna : ¬ S.B.Adj S.v y := by rw [hy]; exact S.B.loopless.irrefl _
      rw [ite_eq_right hna, ite_eq_left hy, hy]
      have hc : ∀ w ∈ nbrs S.B S.v, h S.v - h w = -8 := by
        intro w hw
        have hwv : w ≠ S.v := fun e => S.B.loopless.irrefl _ (e ▸ mem_nbrs.1 hw)
        simp [hdef, hwv]
      rw [Finset.sum_congr rfl hc, Finset.sum_const]
      simp only [d, dg, nsmul_eq_mul]
      ring
    · rw [ite_eq_right hy]
      have hc : ∀ w ∈ nbrs S.B y, h y - h w = if w = S.v then 8 else 0 := by
        intro w _
        simp only [hdef, ite_eq_right hy]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq']
      simp [S.B.adj_comm y S.v]
  have hsum : ∀ y, ∑ j ∈ S.N, dipole j S.v y
      = (if S.B.Adj S.v y then 8 else 0) - (if y = S.v then 8 * (S.d : ℤ) else 0) := by
    intro y
    simp only [dipole, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_const, mem_N]
    by_cases hy : y = S.v
    · simp only [ite_eq_left hy, d, dg, N, nsmul_eq_mul]
      ring
    · simp [ite_eq_right hy]
  have hg : lap S.B ((∑ j ∈ S.N, S.f j) - h) = 0 := by
    rw [map_sub, map_sum]
    funext y
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.zero_apply, S.lap_f]
    rw [hsum, hlh]
    ring
  have hk := lap_ker S.two.conn _ hg x S.v
  simp only [Pi.sub_apply, Finset.sum_apply, S.f_v, Finset.sum_const_zero, hdef, ite_eq_right hx,
    ite_true] at hk
  linarith

theorem f_energy (i : V) :
    ∑ x, ∑ y ∈ nbrs S.B x, (S.f i x - S.f i y) ^ 2 = 16 * S.f i i := by
  rw [lap_energy, S.lap_f, sum_mul_dipole, S.f_v]
  ring

/-! ### Lemma 4.2 -/

theorem ne_v_of_mem_N₀ {i : V} (hi : i ∈ S.N) : i ≠ S.v :=
  (S.B.ne_of_adj (S.mem_N.1 hi)).symm

theorem M_row (i : V) (hi : i ∈ S.N) : S.M i i + ∑ j ∈ S.N.erase i, S.M i j = 8 := by
  have h := S.f_sum i (S.ne_v_of_mem_N₀ hi)
  rw [← Finset.add_sum_erase _ _ hi] at h
  exact h

theorem M_off (i : V) (hi : i ∈ S.N) (j : V) (hj : j ∈ S.N.erase i) :
    1 ≤ S.M i j ∧ S.M i j ≤ S.M i i - 1 := by
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hjN : j ∈ S.N := Finset.mem_of_mem_erase hj
  have h := S.f_bounds i j (S.ne_v_of_mem_N₀ hi) hji (S.ne_v_of_mem_N₀ hjN)
  have hs : S.M i j = S.f i j := S.f_symm j i
  rw [hs]
  exact h

theorem card_erase_N₀ (i : V) (hi : i ∈ S.N) : ((S.N.erase i).card : ℤ) = (S.d : ℤ) - 1 := by
  have h1 := Finset.card_erase_add_one hi
  have h2 : S.N.card = S.d := rfl
  omega

theorem M_ge_two (i : V) (hi : i ∈ S.N) : 2 ≤ S.M i i := by
  obtain ⟨x, hxi, hxv⟩ := S.two.exists_third i S.v
  have h := S.f_bounds i x (S.ne_v_of_mem_N₀ hi) hxi hxv
  have hs : S.M i i = S.f i i := rfl
  omega

theorem M_le (i : V) (hi : i ∈ S.N) : S.M i i ≤ 9 - (S.d : ℤ) := by
  have h1 := S.M_row i hi
  have h2 : (S.N.erase i).card • (1 : ℤ) ≤ ∑ j ∈ S.N.erase i, S.M i j :=
    Finset.card_nsmul_le_sum _ _ _ fun j hj => (S.M_off i hi j hj).1
  rw [nsmul_eq_mul, mul_one, S.card_erase_N₀ i hi] at h2
  omega

theorem d_le : S.d ≤ 7 := by
  by_contra hd
  have hpos : 0 < S.N.card := by
    have : S.N.card = S.d := rfl
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
  have h1 := S.M_ge_two i hi
  have h2 := S.M_le i hi
  omega

theorem M_diag (hd : S.d ≤ 6) (i : V) (hi : i ∈ S.N) :
    3 ≤ S.M i i ∧ S.M i i ≤ 9 - (S.d : ℤ) := by
  refine ⟨?_, S.M_le i hi⟩
  by_contra hlt
  have h0 := S.M_ge_two i hi
  have h1 := S.M_row i hi
  have h2 : ∑ j ∈ S.N.erase i, S.M i j ≤ (S.N.erase i).card • (1 : ℤ) :=
    Finset.sum_le_card_nsmul _ _ _ fun j hj => by
      have := (S.M_off i hi j hj).2
      omega
  rw [nsmul_eq_mul, mul_one, S.card_erase_N₀ i hi] at h2
  omega

theorem adj_iff_of_seven (hd : S.d = 7) (i : V) (hi : i ∈ S.N) (x : V) (hxi : x ≠ i)
    (hxv : x ≠ S.v) : S.B.Adj x i ↔ S.B.Adj x S.v := by
  have hiv : i ≠ S.v := S.ne_v_of_mem_N₀ hi
  have hM : S.f i i = 2 := by
    have h1 := S.M_ge_two i hi
    have h2 := S.M_le i hi
    have hs : S.M i i = S.f i i := rfl
    omega
  have hval : ∀ y, S.f i y = 1 + (if y = i then 1 else 0) - (if y = S.v then 1 else 0) := by
    intro y
    by_cases h1 : y = i
    · rw [h1, ite_eq_left rfl, ite_eq_right hiv, hM]; rfl
    · by_cases h2 : y = S.v
      · rw [h2, ite_eq_right hiv.symm, ite_eq_left rfl, S.f_v]; rfl
      · have := S.f_bounds i y hiv h1 h2
        rw [ite_eq_right h1, ite_eq_right h2]
        omega
  have hl : lap S.B (S.f i) x = 0 := by rw [S.lap_f]; simp [dipole, hxi, hxv]
  rw [lap_apply] at hl
  have hs : ∑ y ∈ nbrs S.B x, (S.f i x - S.f i y)
      = (if S.B.Adj x S.v then 1 else 0) - (if S.B.Adj x i then 1 else 0) := by
    have hc : ∀ y ∈ nbrs S.B x, S.f i x - S.f i y
        = (if y = S.v then 1 else 0) - (if y = i then 1 else 0) := by
      intro y _
      rw [hval x, hval y, ite_eq_right hxi, ite_eq_right hxv]
      ring
    rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [mem_nbrs]
  rw [hs] at hl
  by_cases h1 : S.B.Adj x S.v <;> by_cases h2 : S.B.Adj x i <;> simp [h1, h2] at hl ⊢

theorem d_seven (hd : S.d = 7) : Nonempty (S.B ≃g (⊤ : SimpleGraph (Fin 8))) := by
  have hNN : ∀ i ∈ S.N, ∀ j ∈ S.N, i ≠ j → S.B.Adj i j := by
    intro i hi j hj hij
    exact (S.adj_iff_of_seven hd j hj i hij (S.ne_v_of_mem_N₀ hi)).2 (S.mem_N.1 hi).symm
  have hU : ∀ x, x ≠ S.v → ¬ S.B.Adj S.v x → ∀ i ∈ S.N, ¬ S.B.Adj x i := by
    intro x hxv hx i hi hxi
    have hne : x ≠ i := fun e => hx (e ▸ S.mem_N.1 hi)
    exact hx ((S.adj_iff_of_seven hd i hi x hne hxv).1 hxi).symm
  have hclosed : ∀ y ∈ insert S.v S.N, ∀ z, S.B.Adj y z → z ∈ insert S.v S.N := by
    intro y hy z hyz
    by_contra hz
    rw [Finset.mem_insert, not_or, S.mem_N] at hz
    rcases Finset.mem_insert.1 hy with rfl | hyN
    · exact hz.2 hyz
    · exact hU z hz.1 hz.2 y hyN hyz.symm
  have hwalk : ∀ {a b : V} (_ : S.B.Walk a b), a ∈ insert S.v S.N → b ∈ insert S.v S.N := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h p ih => exact fun ha => ih (hclosed _ ha _ h)
  have hall : ∀ x, x ∈ insert S.v S.N := by
    intro x
    obtain ⟨p⟩ := S.two.conn S.v x
    exact hwalk p (Finset.mem_insert_self _ _)
  have hvN : S.v ∉ S.N := fun h => S.ne_v_of_mem_N₀ h rfl
  have hcard : Fintype.card V = 8 := by
    have h1 : (Finset.univ : Finset V) = insert S.v S.N :=
      Finset.eq_univ_iff_forall.2 hall ▸ rfl
    have h2 : S.N.card = S.d := rfl
    rw [← Finset.card_univ, h1, Finset.card_insert_of_notMem hvN, h2, hd]
  have hadj : ∀ a b, a ≠ b → S.B.Adj a b := by
    intro a b hab
    rcases Finset.mem_insert.1 (hall a) with rfl | ha
    · rcases Finset.mem_insert.1 (hall b) with rfl | hb
      · exact absurd rfl hab
      · exact S.mem_N.1 hb
    · rcases Finset.mem_insert.1 (hall b) with rfl | hb
      · exact (S.mem_N.1 ha).symm
      · exact hNN a ha b hb hab
  let e : V ≃ Fin 8 := Fintype.equivFinOfCardEq hcard
  refine ⟨⟨e, ?_⟩⟩
  intro a b
  rw [SimpleGraph.top_adj]
  constructor
  · intro h
    exact hadj a b fun hab => h (congrArg e hab)
  · intro h hab
    exact S.B.ne_of_adj h (e.injective hab)

/-! ### Components touch two boundary vertices -/

theorem walk_exit : ∀ {x w : V} (p : S.B.Walk x w), x ∈ S.U → w ∉ S.U →
    ∃ y z, S.IG.Reachable x y ∧ y ∈ S.U ∧ S.B.Adj y z ∧ z ∉ S.U ∧ z ∈ p.support := by
  intro x w p
  induction p with
  | nil => intro h1 h2; exact absurd h1 h2
  | @cons a b c h p ih =>
    intro ha hc
    by_cases hb : b ∈ S.U
    · obtain ⟨y, z, hr, hy, hyz, hz, hzs⟩ := ih hb hc
      refine ⟨y, z, ?_, hy, hyz, hz, by simp [hzs]⟩
      exact (SimpleGraph.Adj.reachable (show S.IG.Adj a b from ⟨h, ha, hb⟩)).trans hr
    · exact ⟨a, b, SimpleGraph.Reachable.refl _, ha, h, hb, by simp⟩

theorem touch_of_walk {x w : V} (p : S.B.Walk x w) (hx : x ∈ S.U) (hw : w ∉ S.U) :
    ∃ i ∈ S.N, i ∈ p.support ∧ S.Touches x i := by
  obtain ⟨y, z, hr, hy, hyz, hz, hzs⟩ := S.walk_exit p hx hw
  refine ⟨z, ?_, hzs, y, hr, hyz⟩
  rw [S.mem_U] at hy hz
  rw [S.mem_N]
  by_contra hvz
  have hzv : z = S.v := by
    by_contra hne
    exact hz ⟨hne, hvz⟩
  exact hy.2 (hzv ▸ hyz.symm)

theorem touches_two (x : V) (hx : x ∈ S.U) :
    ∃ i ∈ S.N, ∃ j ∈ S.N, i ≠ j ∧ S.Touches x i ∧ S.Touches x j := by
  have hv : S.v ∉ S.U := by simp
  obtain ⟨p⟩ := S.two.conn x S.v
  obtain ⟨i, hi, -, hti⟩ := S.touch_of_walk p hx hv
  have hxi : x ≠ i := by
    intro e
    rw [S.mem_U] at hx
    exact hx.2 (e ▸ S.mem_N.1 hi)
  obtain ⟨q, hq⟩ := S.two.2 i x S.v hxi (S.ne_v_of_mem_N₀ hi).symm
  obtain ⟨j, hj, hjs, htj⟩ := S.touch_of_walk q hx hv
  exact ⟨i, hi, j, hj, fun e => hq (e ▸ hjs), hti, htj⟩

/-- Lemmas 4.1 and 4.2, and the fact that every component touches two boundary vertices. -/
theorem potFacts' : S.PotFacts where
  lap_f := S.lap_f
  f_v := S.f_v
  f_symm := S.f_symm
  f_bounds := S.f_bounds
  f_sum := S.f_sum
  f_energy := S.f_energy
  d_le := S.d_le
  d_seven := S.d_seven
  M_diag := S.M_diag
  touches_two := S.touches_two

end Setup

theorem Setup.potFacts {V : Type*} [Fintype V] (S : Setup V) : S.PotFacts := S.potFacts'

end Jac8

#print axioms Jac8.Setup.potFacts
