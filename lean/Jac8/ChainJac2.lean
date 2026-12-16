/-
  Jacobians of the chains: the Laplacian of a chain in coordinates, and the upper bound
  `|Jac(Γ_m^e)| ≤ 2^(3m-4+e)` from an explicit chain of generators.
-/
import Jac8.ChainJac1

namespace Jac8

/-! ### The Laplacian of a chain -/

/-- The layer `i` of the chain `Γ_m^e` carries an edge. -/
def chEd (m e i : ℕ) : Prop := (i = 0 ∧ 1 ≤ e) ∨ (i + 1 = m ∧ 2 ≤ e)

instance (m e i : ℕ) : Decidable (chEd m e i) := by unfold chEd; infer_instance

/-- A function on the vertices of a chain given in coordinates. -/
def ofZ {m : ℕ} (Z : ℕ → Bool → ℤ) : Fin m × Bool → ℤ := fun p => Z p.1.val p.2

@[simp] theorem ofZ_apply {m : ℕ} (Z : ℕ → Bool → ℤ) (i : Fin m) (s : Bool) :
    ofZ Z (i, s) = Z i.val s := rfl

theorem sum_fin_ite (m k : ℕ) (g : ℕ → ℤ) :
    ∑ j : Fin m, (if j.val = k then g j.val else 0) = if k < m then g k else 0 := by
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin m)]
    · simp
    · intro j _ hj
      have : j.val ≠ k := fun h => hj (Fin.ext h)
      simp [this]
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    have : j.val ≠ k := by have := j.2; omega
    simp [this]

theorem sum_prod_ite (m k : ℕ) (g : ℕ → Bool → ℤ) :
    ∑ y : Fin m × Bool, (if y.1.val = k then g y.1.val y.2 else 0)
      = if k < m then g k false + g k true else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have : ∀ j : Fin m, (if j.val = k then g j.val true else 0) + (if j.val = k then g j.val false else 0)
      = if j.val = k then (g j.val false + g j.val true) else 0 := by
    intro j; split_ifs <;> ring
  simp only [this]
  exact sum_fin_ite m k fun j => g j false + g j true

/-- The Laplacian of the chain `Γ_m^e` in coordinates. -/
theorem lap_chain (m e : ℕ) (Z : ℕ → Bool → ℤ) (i : Fin m) (s : Bool) :
    lap (chain m e) (ofZ Z) (i, s) =
      (if 0 < i.val then 2 * Z i.val s - Z (i.val - 1) false - Z (i.val - 1) true else 0)
      + (if i.val + 1 < m then 2 * Z i.val s - Z (i.val + 1) false - Z (i.val + 1) true else 0)
      + (if chEd m e i.val then Z i.val s - Z i.val (!s) else 0) := by
  classical
  rw [lap_apply']
  have key : ∀ y : Fin m × Bool,
      (if (chain m e).Adj (i, s) y then ofZ Z (i, s) - ofZ Z y else 0)
      = (if y.1.val = i.val - 1 then (if 0 < i.val then Z i.val s - Z y.1.val y.2 else 0) else 0)
        + (if y.1.val = i.val + 1 then Z i.val s - Z y.1.val y.2 else 0)
        + (if y.1.val = i.val then
            (if y.2 = (!s) ∧ chEd m e i.val then Z i.val s - Z y.1.val y.2 else 0) else 0) := by
    rintro ⟨j, b⟩
    have hadj : (chain m e).Adj (i, s) (j, b) ↔
        (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∨ (i = j ∧ s ≠ b ∧ chEd m e i.val) := Iff.rfl
    simp only [ofZ_apply]
    by_cases h1 : j.val + 1 = i.val
    · rw [ite_eq_left (hadj.2 (Or.inl (Or.inr h1))), ite_eq_left (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
    · by_cases h2 : j.val = i.val + 1
      · rw [ite_eq_left (hadj.2 (Or.inl (Or.inl h2.symm))), ite_eq_right (by omega), ite_eq_left h2,
          ite_eq_right (by omega)]
        simp
      · by_cases h3 : j.val = i.val
        · have hij : i = j := Fin.ext h3.symm
          by_cases h4 : b = (!s) ∧ chEd m e i.val
          · have : s ≠ b := by rw [h4.1]; cases s <;> simp
            rw [ite_eq_left (hadj.2 (Or.inr ⟨hij, this, h4.2⟩)), ite_eq_right h2, ite_eq_left h3, ite_eq_left h4]
            have : ¬ (0 < i.val ∧ j.val = i.val - 1) := by omega
            split_ifs <;> omega
          · have : ¬ (chain m e).Adj (i, s) (j, b) := by
              rw [hadj]
              rintro (h | ⟨_, h5, h6⟩)
              · omega
              · exact h4 ⟨by cases s <;> cases b <;> simp_all, h6⟩
            rw [ite_eq_right this, ite_eq_right h2, ite_eq_left h3, ite_eq_right h4]
            split_ifs <;> omega
        · have : ¬ (chain m e).Adj (i, s) (j, b) := by
            rw [hadj]
            rintro (h | ⟨h5, _, _⟩)
            · omega
            · exact h3 (by rw [h5])
          rw [ite_eq_right this, ite_eq_right h2, ite_eq_right h3]
          split_ifs <;> omega
  simp only [key, Finset.sum_add_distrib]
  rw [sum_prod_ite m (i.val - 1) (fun k b => if 0 < i.val then Z i.val s - Z k b else 0),
    sum_prod_ite m (i.val + 1) (fun k b => Z i.val s - Z k b),
    sum_prod_ite m i.val (fun k b => if b = (!s) ∧ chEd m e i.val then Z i.val s - Z k b else 0)]
  have hi := i.2
  rw [ite_eq_left (by omega : i.val - 1 < m), ite_eq_left hi]
  cases s <;> simp <;> split_ifs <;> ring

/-! ### Vertices and dipoles indexed by natural numbers -/

/-- The vertex in layer `j` (taken modulo `m`). -/
def vx (m : ℕ) [NeZero m] (j : ℕ) (s : Bool) : Fin m × Bool := (Fin.ofNat m j, s)

theorem vx_val (m : ℕ) [NeZero m] (i : Fin m) (s : Bool) : vx m i.val s = (i, s) := by
  simp [vx]

/-- The dipole `e_{(j,a)} - e_{(j',b)}` in coordinates. -/
def dip (j : ℕ) (a : Bool) (j' : ℕ) (b : Bool) : ℕ → Bool → ℤ :=
  fun i s => (if i = j ∧ s = a then 1 else 0) - (if i = j' ∧ s = b then 1 else 0)

theorem coe_ud (m : ℕ) [NeZero m] {j j' : ℕ} (a b : Bool) (hj : j < m) (hj' : j' < m) :
    ((unitDipole (vx m j a) (vx m j' b) : zeroSum (Fin m × Bool)) : Fin m × Bool → ℤ)
      = ofZ (dip j a j' b) := by
  classical
  funext ⟨i, s⟩
  simp [unitDipole, vx, dip, Prod.ext_iff, Fin.ext_iff, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj']

theorem unitDipole_self {V : Type*} [Fintype V] (p : V) : unitDipole p p = 0 := by
  classical
  apply Subtype.ext
  funext x
  simp [unitDipole]

end Jac8

namespace Jac8

/-! ### Generators and relations -/

section Rel

variable (m e : ℕ) [NeZero m]

/-- The class of `A_n = e_{x_n} - e_{y_n}`. -/
noncomputable def chA (n : ℕ) : Jac (chain m e) :=
  Jac.mk _ (unitDipole (vx m n false) (vx m n true))

/-- The class of `e_{x_{n+1}} - e_{x_n}`. -/
noncomputable def chF (n : ℕ) : Jac (chain m e) :=
  Jac.mk _ (unitDipole (vx m (n + 1) false) (vx m n false))

/-- The class of `E_n - E_{n+1}`. -/
noncomputable def chD (n : ℕ) : Jac (chain m e) :=
  Jac.mk _ (unitDipole (vx m n false) (vx m (n + 1) false)
    + unitDipole (vx m n true) (vx m (n + 1) true))

theorem chA_zero_order (hm : 2 ≤ m) : (2 ^ (if 1 ≤ e then 2 else 1)) • chA m e 0 = 0 := by
  unfold chA
  rw [← map_nsmul, Jac.mk_eq_zero]
  refine ⟨ofZ (dip 0 false 0 true), ?_⟩
  funext ⟨⟨i, hi⟩, s⟩
  rw [lap_chain, AddSubgroup.coe_nsmul, coe_ud m _ _ (by omega) (by omega)]
  simp only [Pi.smul_apply, ofZ_apply]
  simp only [dip, chEd, nsmul_eq_mul]
  cases s <;> simp <;> split_ifs <;> omega

theorem chA_order (n : ℕ) (h0 : 0 < n) (h1 : n + 1 < m) : (2 ^ 2) • chA m e n = 0 := by
  unfold chA
  rw [← map_nsmul, Jac.mk_eq_zero]
  refine ⟨ofZ (dip n false n true), ?_⟩
  funext ⟨⟨i, hi⟩, s⟩
  rw [lap_chain, AddSubgroup.coe_nsmul, coe_ud m _ _ (by omega) (by omega)]
  simp only [Pi.smul_apply, ofZ_apply]
  simp only [dip, chEd, nsmul_eq_mul]
  cases s <;> simp <;> split_ifs <;> omega

theorem chD_zero (hm : 2 ≤ m) : chD m e 0 = -((if 1 ≤ e then 2 else 1) • chA m e 0) := by
  have h : Jac.mk (chain m e) ((if 1 ≤ e then 2 else 1) • unitDipole (vx m 0 false) (vx m 0 true)
      + (unitDipole (vx m 0 false) (vx m (0 + 1) false)
        + unitDipole (vx m 0 true) (vx m (0 + 1) true))) = 0 := by
    rw [Jac.mk_eq_zero]
    refine ⟨ofZ (fun i s => if i = 0 ∧ s = false then 1 else 0), ?_⟩
    funext ⟨⟨i, hi⟩, s⟩
    rw [lap_chain, AddSubgroup.coe_add, AddSubgroup.coe_add, AddSubgroup.coe_nsmul,
      coe_ud m _ _ (by omega) (by omega), coe_ud m _ _ (by omega) (by omega),
      coe_ud m _ _ (by omega) (by omega)]
    simp only [Pi.smul_apply, Pi.add_apply, ofZ_apply]
    simp only [dip, chEd, nsmul_eq_mul]
    cases s <;> simp <;> split_ifs <;> omega
  rw [map_add, map_nsmul] at h
  unfold chD chA
  exact eq_neg_of_add_eq_zero_right h

theorem chD_succ (n : ℕ) (h1 : n + 2 < m) :
    chD m e (n + 1) = chD m e n - 2 • chA m e (n + 1) := by
  have h : Jac.mk (chain m e) (2 • unitDipole (vx m (n + 1) false) (vx m (n + 1) true)
      + (unitDipole (vx m (n + 1) false) (vx m (n + 1 + 1) false)
        + unitDipole (vx m (n + 1) true) (vx m (n + 1 + 1) true))
      - (unitDipole (vx m n false) (vx m (n + 1) false)
        + unitDipole (vx m n true) (vx m (n + 1) true))) = 0 := by
    rw [Jac.mk_eq_zero]
    refine ⟨ofZ (fun i s => if i = n + 1 ∧ s = false then 1 else 0), ?_⟩
    funext ⟨⟨i, hi⟩, s⟩
    rw [lap_chain, AddSubgroup.coe_sub, AddSubgroup.coe_add, AddSubgroup.coe_add,
      AddSubgroup.coe_add, AddSubgroup.coe_nsmul,
      coe_ud m _ _ (by omega) (by omega), coe_ud m _ _ (by omega) (by omega),
      coe_ud m _ _ (by omega) (by omega), coe_ud m _ _ (by omega) (by omega),
      coe_ud m _ _ (by omega) (by omega)]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, ofZ_apply]
    simp only [dip, chEd, nsmul_eq_mul]
    cases s <;> simp <;> split_ifs <;> omega
  rw [map_sub, map_add, map_nsmul] at h
  unfold chD chA
  rw [eq_sub_iff_add_eq, add_comm]
  exact sub_eq_zero.1 h

theorem chA_last (n : ℕ) (hn : n + 2 = m) :
    (2 ^ (if 2 ≤ e then 1 else 0)) • chA m e (n + 1) = chD m e n := by
  have h : Jac.mk (chain m e) ((2 ^ (if 2 ≤ e then 1 else 0)) •
        unitDipole (vx m (n + 1) false) (vx m (n + 1) true)
      - (unitDipole (vx m n false) (vx m (n + 1) false)
        + unitDipole (vx m n true) (vx m (n + 1) true))) = 0 := by
    rw [Jac.mk_eq_zero]
    refine ⟨ofZ (fun i s => if i = n + 1 ∧ s = false then 1 else 0), ?_⟩
    funext ⟨⟨i, hi⟩, s⟩
    rw [lap_chain, AddSubgroup.coe_sub, AddSubgroup.coe_add, AddSubgroup.coe_nsmul,
      coe_ud m _ _ (by omega) (by omega), coe_ud m _ _ (by omega) (by omega),
      coe_ud m _ _ (by omega) (by omega)]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, ofZ_apply]
    simp only [dip, chEd, nsmul_eq_mul]
    cases s <;> simp <;> split_ifs <;> omega
  rw [map_sub, map_nsmul] at h
  unfold chD chA
  exact sub_eq_zero.1 h

theorem chF_two (n : ℕ) (h1 : n + 1 < m) :
    (2 ^ 1) • chF m e n = -chD m e n - chA m e n + chA m e (n + 1) := by
  have h : (2 ^ 1) • unitDipole (vx m (n + 1) false) (vx m n false)
      = -(unitDipole (vx m n false) (vx m (n + 1) false)
        + unitDipole (vx m n true) (vx m (n + 1) true))
        - unitDipole (vx m n false) (vx m n true)
        + unitDipole (vx m (n + 1) false) (vx m (n + 1) true) := by
    apply Subtype.ext
    funext ⟨⟨i, hi⟩, s⟩
    rw [AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_neg, AddSubgroup.coe_add,
      AddSubgroup.coe_nsmul,
      coe_ud m _ _ (by omega) (by omega), coe_ud m _ _ (by omega) (by omega),
      coe_ud m _ _ (by omega) (by omega), coe_ud m _ _ (by omega) (by omega),
      coe_ud m _ _ (by omega) (by omega)]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, ofZ_apply]
    simp only [dip, nsmul_eq_mul]
    cases s <;> simp
    omega
  unfold chF chD chA
  rw [← map_nsmul, h, map_add, map_sub, map_neg]

end Rel

/-! ### The chain of generators -/

/-- The exponents of the chain of generators. -/
def chC (m e n : ℕ) : ℕ :=
  if n = 0 then (if 1 ≤ e then 2 else 1) else if n + 1 < m then 2
  else if n + 1 = m then (if 2 ≤ e then 1 else 0) else 1

theorem chC_sum1 (m e j : ℕ) (hj : j + 1 < m) :
    ∑ n ∈ Finset.range (j + 1), chC m e n = (if 1 ≤ e then 2 else 1) + 2 * j := by
  induction j with
  | zero => simp [chC]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have : chC m e (j + 1) = 2 := by
      unfold chC
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [this]; ring

theorem chC_sum2 (m e : ℕ) (hm : 2 ≤ m) :
    ∑ n ∈ Finset.range m, chC m e n
      = (if 1 ≤ e then 2 else 1) + 2 * (m - 2) + (if 2 ≤ e then 1 else 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [Finset.sum_range_succ, chC_sum1 (k + 2) e k (by omega)]
  have : chC (k + 2) e (k + 1) = if 2 ≤ e then 1 else 0 := by
    unfold chC
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [this, Nat.add_sub_cancel]

theorem chC_sum3 (m e : ℕ) (hm : 2 ≤ m) (j : ℕ) :
    ∑ n ∈ Finset.range (m + j), chC m e n
      = (if 1 ≤ e then 2 else 1) + 2 * (m - 2) + (if 2 ≤ e then 1 else 0) + j := by
  induction j with
  | zero => exact chC_sum2 m e hm
  | succ j ih =>
    rw [← add_assoc, Finset.sum_range_succ, ih]
    have : chC m e (m + j) = 1 := by
      unfold chC
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [this]; ring

theorem chC_sum (m e : ℕ) (hm : 2 ≤ m) (he : e ≤ 2) :
    ∑ n ∈ Finset.range (2 * m - 1), chC m e n = 3 * m - 4 + e := by
  have h : 2 * m - 1 = m + (m - 1) := by omega
  rw [h, chC_sum3 m e hm]
  split_ifs <;> omega

section Bound

variable (m e : ℕ) [NeZero m]

/-- The chain of generators: first the `A_n`, then the `e_{x_{n+1}} - e_{x_n}`. -/
noncomputable def chGen (n : ℕ) : Jac (chain m e) :=
  if n < m then chA m e n else chF m e (n - m)

theorem chA_mem (n t : ℕ) (ht : t < n) (htm : t < m) :
    chA m e t ∈ AddSubgroup.closure (chGen m e '' Set.Iio n) :=
  AddSubgroup.subset_closure ⟨t, ht, by simp [chGen, htm]⟩

theorem chGen_mono {n n' : ℕ} (h : n ≤ n') :
    AddSubgroup.closure (chGen m e '' Set.Iio n) ≤ AddSubgroup.closure (chGen m e '' Set.Iio n') :=
  AddSubgroup.closure_mono (Set.image_mono (Set.Iio_subset_Iio h))

theorem chD_mem (hm : 2 ≤ m) (i : ℕ) (hi : i + 1 < m) :
    chD m e i ∈ AddSubgroup.closure (chGen m e '' Set.Iio (i + 1)) := by
  induction i with
  | zero =>
    rw [chD_zero m e hm]
    exact neg_mem (nsmul_mem (chA_mem m e 1 0 (by omega) (by omega)) _)
  | succ i ih =>
    rw [chD_succ m e i (by omega)]
    exact sub_mem (chGen_mono m e (by omega) (ih (by omega)))
      (nsmul_mem (chA_mem m e _ (i + 1) (by omega) (by omega)) _)

theorem chGen_rel (hm : 2 ≤ m) (n : ℕ) (hn : n < 2 * m - 1) :
    (2 ^ chC m e n) • chGen m e n ∈ AddSubgroup.closure (chGen m e '' Set.Iio n) := by
  by_cases h0 : n = 0
  · subst h0
    have hc : chC m e 0 = if 1 ≤ e then 2 else 1 := by simp [chC]
    have hg : chGen m e 0 = chA m e 0 := by
      unfold chGen; exact ite_eq_left (by omega)
    rw [hc, hg, chA_zero_order m e hm]
    exact zero_mem _
  · by_cases h1 : n + 1 < m
    · have hc : chC m e n = 2 := by
        unfold chC; rw [ite_eq_right h0, ite_eq_left h1]
      have hg : chGen m e n = chA m e n := by
        unfold chGen; exact ite_eq_left (by omega)
      rw [hc, hg, chA_order m e n (by omega) h1]
      exact zero_mem _
    · by_cases h2 : n + 1 = m
      · have hc : chC m e n = if 2 ≤ e then 1 else 0 := by
          unfold chC; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
        have hg : chGen m e n = chA m e n := by
          unfold chGen; exact ite_eq_left (by omega)
        rw [hc, hg]
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        rw [chA_last m e k (by omega)]
        exact chD_mem m e hm k (by omega)
      · have hc : chC m e n = 1 := by
          unfold chC; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
        have hg : chGen m e n = chF m e (n - m) := by
          unfold chGen; exact ite_eq_right (by omega)
        rw [hc, hg, chF_two m e (n - m) (by omega)]
        have hD := chGen_mono m e (show n - m + 1 ≤ n by omega)
          (chD_mem m e hm (n - m) (by omega))
        exact add_mem (sub_mem (neg_mem hD) (chA_mem m e n (n - m) (by omega) (by omega)))
          (chA_mem m e n (n - m + 1) (by omega) (by omega))

theorem chGen_top (hm : 2 ≤ m) :
    AddSubgroup.closure (chGen m e '' Set.Iio (2 * m - 1)) = ⊤ := by
  set H := AddSubgroup.closure (chGen m e '' Set.Iio (2 * m - 1)) with hH
  have hA : ∀ t, t < m → chA m e t ∈ H := fun t ht => chA_mem m e _ t (by omega) ht
  have hF : ∀ t, t + 1 < m → chF m e t ∈ H := fun t ht =>
    AddSubgroup.subset_closure ⟨m + t, by simp only [Set.mem_Iio]; omega, by simp [chGen]⟩
  have hx : ∀ n, n < m → Jac.mk (chain m e) (unitDipole (vx m n false) (vx m 0 false)) ∈ H := by
    intro n
    induction n with
    | zero => intro _; rw [unitDipole_self, map_zero]; exact zero_mem _
    | succ n ih =>
      intro hn
      rw [← unitDipole_add _ (vx m n false), map_add]
      exact add_mem (hF n hn) (ih (by omega))
  refine jac_mem_of_dipoles _ (vx m 0 false) H ?_
  rintro ⟨i, s⟩
  rw [← vx_val m i s]
  cases s
  · exact hx _ i.2
  · rw [← unitDipole_add _ (vx m i.val false), map_add, ← unitDipole_neg, map_neg]
    exact add_mem (neg_mem (hA _ i.2)) (hx _ i.2)

end Bound

/-- The Jacobian of the chain `Γ_m^e` is finite of order at most `2^(3m-4+e)`. -/
theorem chain_card (m e : ℕ) (hm : 2 ≤ m) (he : e ≤ 2) :
    Finite (Jac (chain m e)) ∧ Nat.card (Jac (chain m e)) ≤ 2 ^ (3 * m - 4 + e) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨hf, hc⟩ := card_closure_chain_le (chGen m e) (chC m e) (2 * m - 1) (chGen_rel m e hm)
  rw [chGen_top m e hm] at hf hc
  rw [AddSubgroup.card_top, chC_sum m e hm he] at hc
  exact ⟨Finite.of_equiv _ AddSubgroup.topEquiv.toEquiv, hc⟩

end Jac8
