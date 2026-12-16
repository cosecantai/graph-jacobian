/-
  Lemma 4.3 (harmonic measure) and Lemma 4.4 (block inverse identities), in the form
  `Setup.HarmFacts`, deduced from `Setup.PotFacts`.
-/
import Jac8.Defs

open Classical

namespace Jac8

variable {V : Type*} [Fintype V]

/-! ### Generalities -/

theorem lap_eq (G : SimpleGraph V) (z : V → ℤ) (x : V) :
    lap G z x = (dg G x : ℤ) * z x - ∑ y ∈ nbrs G x, z y := by
  rw [lap_apply, Finset.sum_sub_distrib, Finset.sum_const, dg, nsmul_eq_mul]

/-- If `g` is harmonic at `w` and no neighbour of `w` has a larger value, then all neighbours
of `w` have the value `g w`. -/
theorem harm_nbr_eq (G : SimpleGraph V) (g : V → ℚ) (w : V)
    (hh : (dg G w : ℚ) * g w = ∑ z ∈ nbrs G w, g z)
    (hle : ∀ z ∈ nbrs G w, g z ≤ g w) : ∀ z ∈ nbrs G w, g z = g w := by
  have h0 : ∑ z ∈ nbrs G w, (g w - g z) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hh]
    simp [dg]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun z hz => sub_nonneg.mpr (hle z hz))).mp h0
  intro z hz
  linarith [h1 z hz]

namespace Setup

variable (S : Setup V)

theorem walk_mem_U {a b : V} (p : S.IG.Walk a b) (ha : a ∈ S.U) : b ∈ S.U := by
  induction p with
  | nil => exact ha
  | cons h p ih => exact ih h.2.2

theorem reach_mem_U {a b : V} (ha : a ∈ S.U) (h : S.IG.Reachable a b) : b ∈ S.U := by
  obtain ⟨p⟩ := h
  exact S.walk_mem_U p ha

theorem nbr_of_U {y z : V} (hy : y ∈ S.U) (h : S.B.Adj y z) : z ∈ S.N ∨ z ∈ S.U := by
  rw [mem_U] at hy
  by_cases hz : S.B.Adj S.v z
  · left
    rw [mem_N]
    exact hz
  · right
    rw [mem_U]
    refine ⟨?_, hz⟩
    rintro rfl
    exact hy.2 h.symm

theorem not_mem_U_of_mem_N {i : V} (hi : i ∈ S.N) : i ∉ S.U := fun h =>
  (S.mem_U.mp h).2 (S.mem_N.mp hi)

theorem ne_v_of_mem_N {i : V} (hi : i ∈ S.N) : i ≠ S.v := by
  rintro rfl
  exact S.B.loopless.irrefl _ (S.mem_N.mp hi)

theorem ne_of_mem_U_of_mem_N {x i : V} (hx : x ∈ S.U) (hi : i ∈ S.N) : x ≠ i := by
  rintro rfl
  exact S.not_mem_U_of_mem_N hi hx

/-! ### The maximum principle on a component -/

section MaxPrinciple

variable (g : V → ℚ) (x₀ : V) (M : ℚ)

theorem smp_step
    (hharm : ∀ y, S.IG.Reachable x₀ y → (dg S.B y : ℚ) * g y = ∑ z ∈ nbrs S.B y, g z)
    (hx₀ : x₀ ∈ S.U)
    (hK : ∀ w, S.IG.Reachable x₀ w → g w ≤ M)
    (hN : ∀ i ∈ S.N, S.Touches x₀ i → g i ≤ M)
    {w : V} (hw : S.IG.Reachable x₀ w) (hgw : g w = M) :
    ∀ z ∈ nbrs S.B w, g z = M := by
  have hwU := S.reach_mem_U hx₀ hw
  have h1 := harm_nbr_eq S.B g w (hharm w hw) (fun z hz => by
    rw [hgw]
    rw [mem_nbrs] at hz
    rcases S.nbr_of_U hwU hz with h | h
    · exact hN z h ⟨w, hw, hz⟩
    · exact hK z (hw.trans (SimpleGraph.Adj.reachable ⟨hz, hwU, h⟩)))
  intro z hz
  rw [h1 z hz, hgw]

theorem smp_walk
    (hharm : ∀ y, S.IG.Reachable x₀ y → (dg S.B y : ℚ) * g y = ∑ z ∈ nbrs S.B y, g z)
    (hx₀ : x₀ ∈ S.U)
    (hK : ∀ w, S.IG.Reachable x₀ w → g w ≤ M)
    (hN : ∀ i ∈ S.N, S.Touches x₀ i → g i ≤ M)
    {a b : V} (p : S.IG.Walk a b) (ha : S.IG.Reachable x₀ a) (hga : g a = M) : g b = M := by
  induction p with
  | nil => exact hga
  | cons h p ih =>
    exact ih (ha.trans h.reachable)
      (S.smp_step g x₀ M hharm hx₀ hK hN ha hga _ (mem_nbrs.mpr h.1))

/-- Strong maximum principle: if the maximum `M` of `g` over the component of `x₀` and the
boundary vertices it touches is attained in the component, then `g` equals `M` at all
neighbours of the component. -/
theorem smp
    (hharm : ∀ y, S.IG.Reachable x₀ y → (dg S.B y : ℚ) * g y = ∑ z ∈ nbrs S.B y, g z)
    (hx₀ : x₀ ∈ S.U)
    (hK : ∀ w, S.IG.Reachable x₀ w → g w ≤ M)
    (hN : ∀ i ∈ S.N, S.Touches x₀ i → g i ≤ M)
    {y : V} (hy : S.IG.Reachable x₀ y) (hgy : g y = M) :
    ∀ w, S.IG.Reachable x₀ w → ∀ z ∈ nbrs S.B w, g z = M := by
  intro w hw
  obtain ⟨p⟩ := hy.symm.trans hw
  exact S.smp_step g x₀ M hharm hx₀ hK hN hw
    (S.smp_walk g x₀ M hharm hx₀ hK hN p hy hgy)

/-- Maximum principle on the component of `x₀`. -/
theorem maxp (hP : S.PotFacts) (C : ℚ) (hx₀ : x₀ ∈ S.U)
    (hharm : ∀ y, S.IG.Reachable x₀ y → (dg S.B y : ℚ) * g y = ∑ z ∈ nbrs S.B y, g z)
    (hN : ∀ i ∈ S.N, S.Touches x₀ i → g i ≤ C) : g x₀ ≤ C := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun y => S.IG.Reachable x₀ y)) g
    ⟨x₀, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy hmax
  have hCy : C < g y := lt_of_lt_of_le hcon (hmax x₀ (SimpleGraph.Reachable.refl _))
  obtain ⟨i, hi, _, _, _, ⟨w, hw, hwi⟩, _⟩ := hP.touches_two x₀ hx₀
  have h1 := S.smp g x₀ (g y) hharm hx₀ hmax (fun i hi ht => (hN i hi ht).trans hCy.le) hy rfl
    w hw i (mem_nbrs.mpr hwi)
  have h2 := hN i hi ⟨w, hw, hwi⟩
  linarith

/-- Minimum principle on the component of `x₀`. -/
theorem minp (hP : S.PotFacts) (C : ℚ) (hx₀ : x₀ ∈ S.U)
    (hharm : ∀ y, S.IG.Reachable x₀ y → (dg S.B y : ℚ) * g y = ∑ z ∈ nbrs S.B y, g z)
    (hN : ∀ i ∈ S.N, S.Touches x₀ i → C ≤ g i) : C ≤ g x₀ := by
  have h := S.maxp (fun y => - g y) x₀ hP (-C) hx₀
    (fun y hy => by
      simp only [mul_neg, Finset.sum_neg_distrib, neg_inj]
      exact hharm y hy)
    (fun i hi ht => by
      simp only [neg_le_neg_iff]
      exact hN i hi ht)
  simpa using h

end MaxPrinciple

/-! ### Existence of the harmonic measure -/

/-- The operator of the Dirichlet problem. -/
noncomputable def harmT : (V → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun g x := if x ∈ S.U then (dg S.B x : ℚ) * g x - ∑ y ∈ nbrs S.B x, g y else g x
  map_add' g h := by
    funext x
    simp only [Pi.add_apply]
    split_ifs
    · rw [Finset.sum_add_distrib]; ring
    · rfl
  map_smul' c g := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [← Finset.mul_sum]; ring
    · rfl

theorem harmT_apply (g : V → ℚ) (x : V) :
    S.harmT g x = if x ∈ S.U then (dg S.B x : ℚ) * g x - ∑ y ∈ nbrs S.B x, g y else g x := rfl

theorem harmT_inj (hP : S.PotFacts) : Function.Injective S.harmT := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  have hout : ∀ x, x ∉ S.U → g x = 0 := fun x hx => by
    have h := congrFun hg x
    rw [harmT_apply, if_neg hx] at h
    exact h
  have hin : ∀ x ∈ S.U, (dg S.B x : ℚ) * g x = ∑ y ∈ nbrs S.B x, g y := fun x hx => by
    have h := congrFun hg x
    rw [harmT_apply, if_pos hx] at h
    have h' : (dg S.B x : ℚ) * g x - ∑ y ∈ nbrs S.B x, g y = 0 := h
    linarith
  have hNz : ∀ i ∈ S.N, g i = 0 := fun i hi => hout i (S.not_mem_U_of_mem_N hi)
  funext x
  by_cases hx : x ∈ S.U
  · apply le_antisymm
    · exact S.maxp g x hP 0 hx (fun y hy => hin y (S.reach_mem_U hx hy))
        (fun i hi _ => (hNz i hi).le)
    · exact S.minp g x hP 0 hx (fun y hy => hin y (S.reach_mem_U hx hy))
        (fun i hi _ => (hNz i hi).ge)
  · exact hout x hx

theorem exists_harm (hP : S.PotFacts) : ∃ p : V → V → ℚ, S.IsHarmMeasure p := by
  have hsurj : Function.Surjective S.harmT :=
    LinearMap.injective_iff_surjective.mp (S.harmT_inj hP)
  choose q hq using fun j : V => hsurj (Pi.single j 1)
  refine ⟨fun x j => q j x, ?_, ?_⟩
  · intro i hi j hj
    have h := congrFun (hq j) i
    rw [harmT_apply, if_neg (S.not_mem_U_of_mem_N hi)] at h
    show q j i = _
    rw [h, Pi.single_apply]
  · intro x hx j hj
    have h := congrFun (hq j) x
    rw [harmT_apply, if_pos hx, Pi.single_apply, if_neg (S.ne_of_mem_U_of_mem_N hx hj)] at h
    show (dg S.B x : ℚ) * q j x = ∑ y ∈ nbrs S.B x, q j y
    linarith

theorem p_isHarm' (hP : S.PotFacts) : S.IsHarmMeasure S.p := by
  have h := S.exists_harm hP
  unfold p
  rw [dif_pos h]
  exact h.choose_spec

/-! ### Consequences -/

theorem dirichlet' (hP : S.PotFacts) (hH : S.IsHarmMeasure S.p) (g : V → ℚ) (x₀ : V)
    (hx₀ : x₀ ∈ S.U)
    (hharm : ∀ y, S.IG.Reachable x₀ y → (dg S.B y : ℚ) * g y = ∑ z ∈ nbrs S.B y, g z) :
    g x₀ = ∑ i ∈ S.N, S.p x₀ i * g i := by
  have hh : ∀ y, S.IG.Reachable x₀ y →
      (dg S.B y : ℚ) * (g y - ∑ i ∈ S.N, S.p y i * g i)
        = ∑ z ∈ nbrs S.B y, (g z - ∑ i ∈ S.N, S.p z i * g i) := by
    intro y hy
    have hyU := S.reach_mem_U hx₀ hy
    rw [Finset.sum_sub_distrib, mul_sub, hharm y hy, Finset.sum_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_mul, ← hH.2 y hyU i hi]
    ring
  have hN : ∀ i ∈ S.N, g i - ∑ j ∈ S.N, S.p i j * g j = 0 := by
    intro i hi
    rw [Finset.sum_congr rfl (fun j hj => by rw [hH.1 i hi j hj])]
    simp [hi]
  have h1 := S.maxp (fun y => g y - ∑ i ∈ S.N, S.p y i * g i) x₀ hP 0 hx₀ hh
    (fun i hi _ => (hN i hi).le)
  have h2 := S.minp (fun y => g y - ∑ i ∈ S.N, S.p y i * g i) x₀ hP 0 hx₀ hh
    (fun i hi _ => (hN i hi).ge)
  have h1' : g x₀ - ∑ i ∈ S.N, S.p x₀ i * g i ≤ 0 := h1
  have h2' : 0 ≤ g x₀ - ∑ i ∈ S.N, S.p x₀ i * g i := h2
  linarith

theorem p_nonneg' (hP : S.PotFacts) (hH : S.IsHarmMeasure S.p) :
    ∀ x ∈ S.U, ∀ i ∈ S.N, 0 ≤ S.p x i := by
  intro x hx i hi
  refine S.minp (fun y => S.p y i) x hP 0 hx
    (fun y hy => hH.2 y (S.reach_mem_U hx hy) i hi) (fun l hl _ => ?_)
  show 0 ≤ S.p l i
  rw [hH.1 l hl i hi]
  split_ifs <;> norm_num

theorem p_sum' (hP : S.PotFacts) (hH : S.IsHarmMeasure S.p) :
    ∀ x ∈ S.U, ∑ i ∈ S.N, S.p x i = 1 := by
  intro x hx
  have h := S.dirichlet' hP hH (fun _ => 1) x hx (fun y _ => by simp [dg])
  simp only [mul_one] at h
  exact h.symm

theorem p_pos_iff' (hP : S.PotFacts) (hH : S.IsHarmMeasure S.p) :
    ∀ x ∈ S.U, ∀ i ∈ S.N, (0 < S.p x i ↔ S.Touches x i) := by
  intro x hx i hi
  have hharm : ∀ y, S.IG.Reachable x y →
      (dg S.B y : ℚ) * S.p y i = ∑ z ∈ nbrs S.B y, S.p z i :=
    fun y hy => hH.2 y (S.reach_mem_U hx hy) i hi
  constructor
  · intro hpos
    by_contra hnt
    have h := S.maxp (fun y => S.p y i) x hP 0 hx hharm (fun l hl ht => by
      show S.p l i ≤ 0
      rw [hH.1 l hl i hi, if_neg]
      rintro rfl
      exact hnt ht)
    have h' : S.p x i ≤ 0 := h
    linarith
  · rintro ⟨w, hw, hwi⟩
    by_contra hnp
    have h0 : S.p x i = 0 := le_antisymm (not_lt.mp hnp) (S.p_nonneg' hP hH x hx i hi)
    have h := S.smp (fun y => - S.p y i) x 0
      (fun y hy => by
        simp only [mul_neg, Finset.sum_neg_distrib, neg_inj]
        exact hharm y hy)
      hx
      (fun y hy => by
        have := S.p_nonneg' hP hH y (S.reach_mem_U hx hy) i hi
        show - S.p y i ≤ 0
        linarith)
      (fun l hl _ => by
        show - S.p l i ≤ 0
        rw [hH.1 l hl i hi]
        split_ifs <;> norm_num)
      (SimpleGraph.Reachable.refl x) (by simp [h0])
      w hw i (mem_nbrs.mpr hwi)
    have h' : - S.p i i = 0 := h
    rw [hH.1 i hi i hi, if_pos rfl] at h'
    norm_num at h'

theorem f_lap_Q (hP : S.PotFacts) (j z : V) :
    (dg S.B z : ℚ) * (S.f j z : ℚ) - ∑ y ∈ nbrs S.B z, (S.f j y : ℚ) = (dipole j S.v z : ℚ) := by
  have h := congrFun (hP.lap_f j) z
  rw [lap_eq] at h
  rw [← h]
  push_cast
  ring

theorem f_harm_Q (hP : S.PotFacts) (j z : V) (hj : z ≠ j) (hv : z ≠ S.v) :
    (dg S.B z : ℚ) * (S.f j z : ℚ) = ∑ y ∈ nbrs S.B z, (S.f j y : ℚ) := by
  have h := S.f_lap_Q hP j z
  rw [dipole_apply, if_neg hj, if_neg hv] at h
  push_cast at h
  linarith

theorem f_eq_pM' (hP : S.PotFacts) (hH : S.IsHarmMeasure S.p) :
    ∀ x ∈ S.U, ∀ j ∈ S.N, (S.f j x : ℚ) = ∑ i ∈ S.N, S.p x i * S.M i j := by
  intro x hx j hj
  exact S.dirichlet' hP hH (fun y => (S.f j y : ℚ)) x hx (fun y hy => by
    have hyU := S.reach_mem_U hx hy
    exact S.f_harm_Q hP j y (S.ne_of_mem_U_of_mem_N hyU hj) (S.mem_U.mp hyU).1)

theorem mixed' (hP : S.PotFacts) (hH : S.IsHarmMeasure S.p) :
    ∀ x ∈ S.U, ∀ y ∈ S.U, ¬ S.IG.Reachable x y →
      ∑ i ∈ S.N, ∑ j ∈ S.N, S.p x i * S.M i j * S.p y j = S.f y x := by
  intro x hx y hy hxy
  have h1 : (S.f y x : ℚ) = ∑ i ∈ S.N, S.p x i * (S.f y i : ℚ) :=
    S.dirichlet' hP hH (fun z => (S.f y z : ℚ)) x hx (fun z hz => by
      have hzU := S.reach_mem_U hx hz
      refine S.f_harm_Q hP y z ?_ (S.mem_U.mp hzU).1
      rintro rfl
      exact hxy hz)
  rw [h1]
  apply Finset.sum_congr rfl
  intro i hi
  have h2 : (S.f y i : ℚ) = ∑ j ∈ S.N, S.p y j * S.M j i := by
    rw [hP.f_symm y i]
    exact S.f_eq_pM' hP hH y hy i hi
  rw [h2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h3 : S.M j i = S.M i j := hP.f_symm i j
  rw [h3]
  ring

/-- Splitting a sum over the neighbours of a boundary vertex. -/
theorem sum_nbrs_N {i : V} (hi : i ∈ S.N) (φ : V → ℚ) :
    ∑ y ∈ nbrs S.B i, φ y = φ S.v + ∑ l ∈ S.N.erase i, (if S.B.Adj i l then φ l else 0)
      + ∑ x ∈ (nbrs S.B i).filter (· ∈ S.U), φ x := by
  have hset : (nbrs S.B i).filter (fun y => ¬ y ∈ S.U)
      = insert S.v ((S.N.erase i).filter (fun l => S.B.Adj i l)) := by
    ext y
    simp only [Finset.mem_filter, mem_nbrs, mem_U, Finset.mem_insert, Finset.mem_erase, mem_N]
    constructor
    · rintro ⟨hiy, hnU⟩
      by_cases hyv : y = S.v
      · exact Or.inl hyv
      · right
        refine ⟨⟨S.B.ne_of_adj hiy.symm, ?_⟩, hiy⟩
        by_contra hc
        exact hnU ⟨hyv, hc⟩
    · rintro (rfl | ⟨⟨_, hvy⟩, hiy⟩)
      · exact ⟨(S.mem_N.mp hi).symm, fun h => h.1 rfl⟩
      · exact ⟨hiy, fun h => h.2 hvy⟩
  have hv : S.v ∉ (S.N.erase i).filter (fun l => S.B.Adj i l) := by
    simp only [Finset.mem_filter, Finset.mem_erase, mem_N]
    rintro ⟨⟨_, h⟩, _⟩
    exact S.B.loopless.irrefl _ h
  have h3 := Finset.sum_filter (s := S.N.erase i) (fun l => S.B.Adj i l) φ
  rw [← Finset.sum_filter_add_sum_filter_not (nbrs S.B i) (· ∈ S.U) φ, hset,
    Finset.sum_insert hv, h3]
  ring

theorem cond_sum' (hP : S.PotFacts) (hH : S.IsHarmMeasure S.p) :
    ∀ i ∈ S.N, ∑ l ∈ S.N.erase i, S.c i l
      = (dg S.B i : ℚ) - 1 - ∑ x ∈ (nbrs S.B i).filter (· ∈ S.U), S.p x i := by
  intro i hi
  have hdg := S.sum_nbrs_N hi (fun _ => 1)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hdg
  change (dg S.B i : ℚ) = _ at hdg
  have hsw : ∑ l ∈ S.N.erase i, ∑ x ∈ (nbrs S.B i).filter (· ∈ S.U), S.p x l
      = ∑ x ∈ (nbrs S.B i).filter (· ∈ S.U), (1 - S.p x i) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_erase_eq_sub hi, S.p_sum' hP hH x (Finset.mem_filter.mp hx).2]
  unfold c
  rw [Finset.sum_add_distrib, hsw, Finset.sum_sub_distrib, hdg]
  ring

theorem cond_identity' (hP : S.PotFacts) (hH : S.IsHarmMeasure S.p) :
    ∀ i ∈ S.N, ∀ j ∈ S.N,
      ((dg S.B i : ℚ) - ∑ x ∈ (nbrs S.B i).filter (· ∈ S.U), S.p x i) * S.M i j
        - ∑ l ∈ S.N.erase i, S.c i l * S.M l j = if i = j then 8 else 0 := by
  intro i hi j hj
  have hnb := S.sum_nbrs_N hi (fun y => (S.f j y : ℚ))
  simp only [hP.f_v j, Int.cast_zero, zero_add] at hnb
  have hlap := S.f_lap_Q hP j i
  rw [dipole_apply, if_neg (S.ne_v_of_mem_N hi)] at hlap
  have hsw : ∑ l ∈ S.N.erase i, (∑ x ∈ (nbrs S.B i).filter (· ∈ S.U), S.p x l) * (S.M l j : ℚ)
      = ∑ x ∈ (nbrs S.B i).filter (· ∈ S.U), (S.f j x : ℚ)
        - (∑ x ∈ (nbrs S.B i).filter (· ∈ S.U), S.p x i) * (S.M i j : ℚ) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_erase_eq_sub hi, S.f_eq_pM' hP hH x (Finset.mem_filter.mp hx).2 j hj]
  have hadj : ∑ l ∈ S.N.erase i, (if S.B.Adj i l then (1 : ℚ) else 0) * (S.M l j : ℚ)
      = ∑ l ∈ S.N.erase i, (if S.B.Adj i l then (S.f j l : ℚ) else 0) := by
    apply Finset.sum_congr rfl
    intro l _
    split_ifs
    · rw [one_mul]; rfl
    · rw [zero_mul]
  have hc : ∑ l ∈ S.N.erase i, S.c i l * (S.M l j : ℚ)
      = ∑ l ∈ S.N.erase i, (if S.B.Adj i l then (1 : ℚ) else 0) * (S.M l j : ℚ)
        + ∑ l ∈ S.N.erase i,
          (∑ x ∈ (nbrs S.B i).filter (· ∈ S.U), S.p x l) * (S.M l j : ℚ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    unfold c
    ring
  have hM : (S.M i j : ℚ) = (S.f j i : ℚ) := rfl
  rw [hc, hsw, hadj, hM]
  have hrhs : ((if i = j then 8 else 0 : ℤ) : ℚ) = if i = j then 8 else 0 := by
    split_ifs <;> norm_num
  rw [← hrhs]
  push_cast at hlap ⊢
  linarith

/-- Lemmas 4.3 and 4.4. -/
theorem harmFacts (hP : S.PotFacts) : S.HarmFacts := by
  have hH := S.p_isHarm' hP
  exact
    { p_isHarm := hH
      p_nonneg := S.p_nonneg' hP hH
      p_sum := S.p_sum' hP hH
      p_pos_iff := S.p_pos_iff' hP hH
      dirichlet := fun g x₀ hx₀ hharm => S.dirichlet' hP hH g x₀ hx₀ hharm
      f_eq_pM := S.f_eq_pM' hP hH
      mixed := S.mixed' hP hH
      cond_identity := S.cond_identity' hP hH
      cond_sum := S.cond_sum' hP hH }

end Setup

end Jac8

#print axioms Jac8.Setup.harmFacts
