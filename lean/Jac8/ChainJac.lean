/-
  The Jacobians of the chains `Γ_m^e` (Proposition 3.2 and Table 1).

  The upper bound `|Jac(Γ_m^e)| ≤ 2^(3m-4+e)` is in `ChainJac2` (an explicit chain of generators).
  Here we give, in each of the five cases, functions that are harmonic modulo `8`, `4`, `2`
  (`ChainJac3`) and test dipoles for which the matrix of pairings is unitriangular modulo `2`
  for a suitable ordering, and apply the criterion `jac_equiv_of_data` of `ChainJac1`.
-/
import Jac8.ChainJac3

namespace Jac8

/-! ### The case `e = 1` -/

theorem chain_jac_e1 (m : ℕ) (hm : 2 ≤ m) : Nonempty (Jac (chain m 1) ≃+ grp (m - 1) 0 0) := by
  obtain ⟨hfin, hcard⟩ := chain_card m 1 hm (by omega)
  refine jac_equiv_of_data (chain m 1) (m - 1) 0 0
    (fun j => ofZ (SZ m 1 j.val)) (fun j => j.elim0) (fun j => j.elim0)
    (fun j x => SZ_harm m 1 j.val hm (by have := j.2; omega) x) (fun j => j.elim0)
    (fun j => j.elim0)
    (Sum.elim (fun j => (⟨j.val, by have := j.2; omega⟩, true))
      (Sum.elim (fun j => j.elim0) (fun j => j.elim0)))
    (fun _ => (⟨m - 1, by omega⟩, true))
    (Sum.elim (fun j => m - j.val) (Sum.elim (fun j => j.elim0) (fun j => j.elim0)))
    ?_ ?_ ?_ (hcard.trans (le_of_eq (pow_grp _ _ _ _ (by omega))))
  · rintro (a | a | a) (b | b | b) h
    all_goals try exact a.elim0
    all_goals try exact b.elim0
    have := a.2; have := b.2
    chain_hyp h
    exact congrArg Sum.inl (Fin.ext (by omega))
  · rintro (a | a | a)
    all_goals try exact a.elim0
    have := a.2
    chain_par
  · rintro (a | a | a) (b | b | b) h
    all_goals try exact a.elim0
    all_goals try exact b.elim0
    have := a.2; have := b.2
    chain_hyp h
    chain_par

/-! ### The case `e = 0` -/

theorem chain_jac_e0_even (m : ℕ) (hm : 2 ≤ m) (h : Even m) :
    Nonempty (Jac (chain m 0) ≃+ grp (m - 2) 1 0) := by
  have hpar : m % 2 = 0 := Nat.even_iff.1 h
  obtain ⟨hfin, hcard⟩ := chain_card m 0 hm (by omega)
  refine jac_equiv_of_data (chain m 0) (m - 2) 1 0
    (fun j => ofZ (SZ m 0 j.val)) (fun _ => ofZ (TZ m)) (fun j => j.elim0)
    (fun j x => SZ_harm m 0 j.val hm (by have := j.2; omega) x) (fun _ x => TZ_harm m hm x)
    (fun j => j.elim0)
    (Sum.elim (fun j => (⟨j.val + 1, by have := j.2; omega⟩, true))
      (Sum.elim (fun _ => (⟨0, by omega⟩, true)) (fun j => j.elim0)))
    (fun _ => (⟨m - 1, by omega⟩, true))
    (Sum.elim (fun j => j.val) (Sum.elim (fun _ => m) (fun j => j.elim0)))
    ?_ ?_ ?_ (hcard.trans (le_of_eq (pow_grp _ _ _ _ (by omega))))
  · rintro (a | a | a) (b | b | b) h
    all_goals try exact a.elim0
    all_goals try exact b.elim0
    all_goals have := a.2; have := b.2; chain_hyp h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (congrArg Sum.inl (Fin.ext (by omega)))
  · rintro (a | a | a)
    all_goals try exact a.elim0
    all_goals have := a.2; chain_par
  · rintro (a | a | a) (b | b | b) h
    all_goals try exact a.elim0
    all_goals try exact b.elim0
    all_goals have := a.2; have := b.2; chain_hyp h
    all_goals chain_par

theorem chain_jac_e0_odd (m : ℕ) (hm : 3 ≤ m) (h : Odd m) :
    Nonempty (Jac (chain m 0) ≃+ grp (m - 2) 0 2) := by
  have hpar : m % 2 = 1 := Nat.odd_iff.1 h
  obtain ⟨hfin, hcard⟩ := chain_card m 0 (by omega) (by omega)
  refine jac_equiv_of_data (chain m 0) (m - 2) 0 2
    (fun j => ofZ (SZ m 0 j.val)) (fun j => j.elim0)
    (fun j => ofZ (fun i s => if j.val = 0 then E0Z i s else XeZ i s))
    (fun j x => SZ_harm m 0 j.val (by omega) (by have := j.2; omega) x) (fun j => j.elim0)
    (fun j x => ?_)
    (Sum.elim (fun j => (⟨j.val + 1, by have := j.2; omega⟩, true))
      (Sum.elim (fun j => j.elim0) (fun j => (⟨0, by omega⟩, decide (j.val = 0)))))
    (Sum.elim (fun _ => (⟨m - 1, by omega⟩, true))
      (Sum.elim (fun j => j.elim0)
        (fun j => (⟨if j.val = 0 then m - 1 else 0, by split_ifs <;> omega⟩, true))))
    (Sum.elim (fun j => j.val) (Sum.elim (fun j => j.elim0) (fun j => m + j.val)))
    ?_ ?_ ?_ (hcard.trans (le_of_eq (pow_grp _ _ _ _ (by omega))))
  · by_cases hj : j.val = 0
    · simp only [hj, ite_true]
      exact E0Z_harm m 0 (by omega) x
    · simp only [hj, ite_false]
      exact XeZ_harm m (by omega) hpar x
  · rintro (a | a | a) (b | b | b) h
    all_goals try exact a.elim0
    all_goals try exact b.elim0
    all_goals have := a.2; have := b.2; chain_hyp h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (congrArg Sum.inr (Fin.ext (by omega)))
  · rintro (a | a | a)
    all_goals try exact a.elim0
    · have := a.2; chain_par
    · obtain ⟨a, ha⟩ := a
      interval_cases a <;> chain_par
  · rintro (a | a | a) (b | b | b) h
    all_goals try exact a.elim0
    all_goals try exact b.elim0
    · have := a.2; have := b.2; chain_hyp h; chain_par
    · have := a.2
      obtain ⟨b, hb⟩ := b
      interval_cases b <;> chain_hyp h <;> chain_par
    · have := b.2
      obtain ⟨a, ha⟩ := a
      interval_cases a <;> chain_hyp h <;> chain_par
    · obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      interval_cases a <;> interval_cases b <;> chain_hyp h <;> chain_par

/-! ### The case `e = 2` -/

theorem chain_jac_e2_odd (m : ℕ) (hm : 3 ≤ m) (h : Odd m) :
    Nonempty (Jac (chain m 2) ≃+ grp (m - 1) 0 1) := by
  have hpar : m % 2 = 1 := Nat.odd_iff.1 h
  obtain ⟨hfin, hcard⟩ := chain_card m 2 (by omega) (by omega)
  refine jac_equiv_of_data (chain m 2) (m - 1) 0 1
    (fun j => ofZ (SZ m 2 j.val)) (fun j => j.elim0) (fun _ => ofZ XaZ)
    (fun j x => SZ_harm m 2 j.val (by omega) (by have := j.2; omega) x) (fun j => j.elim0)
    (fun _ x => XaZ_harm m (by omega) x)
    (Sum.elim (fun j => (⟨j.val + 1 - 2 * (j.val % 2), by have := j.2; omega⟩, true))
      (Sum.elim (fun j => j.elim0) (fun _ => (⟨0, by omega⟩, false))))
    (Sum.elim (fun j => (⟨j.val + 2 - 2 * (j.val % 2), by have := j.2; omega⟩, true))
      (Sum.elim (fun j => j.elim0) (fun _ => (⟨0, by omega⟩, true))))
    (Sum.elim (fun j => if j.val % 2 = 0 then j.val else 2 * m - j.val)
      (Sum.elim (fun j => j.elim0) (fun _ => 3 * m)))
    ?_ ?_ ?_ (hcard.trans (le_of_eq (pow_grp _ _ _ _ (by omega))))
  · rintro (a | a | a) (b | b | b) h
    all_goals try exact a.elim0
    all_goals try exact b.elim0
    all_goals have := a.2; have := b.2; chain_hyp h
    · refine congrArg Sum.inl (Fin.ext ?_)
      rcases Nat.mod_two_eq_zero_or_one a.val with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b.val with hb | hb <;>
      simp only [ha, hb, ite_true, ite_false, one_ne_zero] at h <;> omega
    · rcases Nat.mod_two_eq_zero_or_one a.val with ha | ha <;>
      simp only [ha, ite_true, ite_false, one_ne_zero] at h <;> omega
    · rcases Nat.mod_two_eq_zero_or_one b.val with hb | hb <;>
      simp only [hb, ite_true, ite_false, one_ne_zero] at h <;> omega
    · exact congrArg Sum.inr (congrArg Sum.inr (Fin.ext (by omega)))
  · rintro (a | a | a)
    all_goals try exact a.elim0
    all_goals have := a.2; chain_par
  · rintro (a | a | a) (b | b | b) h
    all_goals try exact a.elim0
    all_goals try exact b.elim0
    all_goals have := a.2; have := b.2; chain_hyp h
    · rcases Nat.mod_two_eq_zero_or_one a.val with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b.val with hb | hb <;>
      simp only [ha, hb, ite_true, ite_false, one_ne_zero] at h <;> chain_par
    · chain_par
    · chain_par
    · chain_par

theorem chain_jac_e2_even (m : ℕ) (hm : 2 ≤ m) (h : Even m) :
    Nonempty (Jac (chain m 2) ≃+ grp (m - 2) 2 0) := by
  have hpar : m % 2 = 0 := Nat.even_iff.1 h
  obtain ⟨hfin, hcard⟩ := chain_card m 2 hm (by omega)
  refine jac_equiv_of_data (chain m 2) (m - 2) 2 0
    (fun j => ofZ (SZ m 2 j.val))
    (fun j => ofZ (fun i s => if j.val = 0 then A0Z i s else WZ i s)) (fun j => j.elim0)
    (fun j x => SZ_harm m 2 j.val hm (by have := j.2; omega) x) (fun j x => ?_)
    (fun j => j.elim0)
    (Sum.elim (fun j => (⟨j.val + 1, by have := j.2; omega⟩, true))
      (Sum.elim (fun j => (⟨0, by omega⟩, decide (j.val = 0))) (fun j => j.elim0)))
    (Sum.elim (fun _ => (⟨m - 1, by omega⟩, true))
      (Sum.elim (fun j => (⟨if j.val = 0 then m - 1 else 0, by split_ifs <;> omega⟩, true))
        (fun j => j.elim0)))
    (Sum.elim (fun j => j.val + 1) (Sum.elim (fun j => if j.val = 0 then 0 else m)
      (fun j => j.elim0)))
    ?_ ?_ ?_ (hcard.trans (le_of_eq (pow_grp _ _ _ _ (by omega))))
  · by_cases hj : j.val = 0
    · simp only [hj, ite_true]
      exact A0Z_harm m 2 hm (by omega) x
    · simp only [hj, ite_false]
      exact WZ_harm m hm hpar x
  · rintro (a | a | a) (b | b | b) h
    all_goals try exact a.elim0
    all_goals try exact b.elim0
    · have := a.2; have := b.2; chain_hyp h
      exact congrArg Sum.inl (Fin.ext (by omega))
    · have := a.2
      obtain ⟨b, hb⟩ := b
      interval_cases b <;> chain_hyp h <;> omega
    · have := b.2
      obtain ⟨a, ha⟩ := a
      interval_cases a <;> chain_hyp h <;> omega
    · obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      interval_cases a <;> interval_cases b <;> chain_hyp h <;> first | rfl | omega
  · rintro (a | a | a)
    all_goals try exact a.elim0
    · have := a.2; chain_par
    · obtain ⟨a, ha⟩ := a
      interval_cases a <;> chain_par
  · rintro (a | a | a) (b | b | b) h
    all_goals try exact a.elim0
    all_goals try exact b.elim0
    · have := a.2; have := b.2; chain_hyp h; chain_par
    · have := a.2
      obtain ⟨b, hb⟩ := b
      interval_cases b <;> chain_hyp h <;> chain_par
    · have := b.2
      obtain ⟨a, ha⟩ := a
      interval_cases a <;> chain_hyp h <;> chain_par
    · obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      interval_cases a <;> interval_cases b <;> chain_hyp h <;> chain_par

/-! ### Annihilation by `8` -/

theorem chain_killed8 (m e : ℕ) (hm : 2 ≤ m) (he : e ≤ 2) : Killed8 (chain m e) := by
  have key : ∀ h a u : ℕ, Nonempty (Jac (chain m e) ≃+ grp h a u) → Killed8 (chain m e) :=
    fun h a u ⟨f⟩ => Killed8.of_equiv f (chGrp_killed h a u)
  rcases Nat.even_or_odd m with hpar | hpar
  · obtain rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    · exact key _ _ _ (chain_jac_e0_even m hm hpar)
    · exact key _ _ _ (chain_jac_e1 m hm)
    · exact key _ _ _ (chain_jac_e2_even m hm hpar)
  · have hm3 : 3 ≤ m := by
      obtain ⟨k, rfl⟩ := hpar
      omega
    obtain rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    · exact key _ _ _ (chain_jac_e0_odd m hm3 hpar)
    · exact key _ _ _ (chain_jac_e1 m hm)
    · exact key _ _ _ (chain_jac_e2_odd m hm3 hpar)

end Jac8

#print axioms Jac8.chain_jac_e0_even
#print axioms Jac8.chain_jac_e0_odd
#print axioms Jac8.chain_jac_e1
#print axioms Jac8.chain_jac_e2_even
#print axioms Jac8.chain_jac_e2_odd
#print axioms Jac8.chain_killed8
