/-
  Jacobians of the chains: functions on the chain `Γ_m^e` that are harmonic modulo `8`, `4`, `2`.
-/
import Jac8.ChainJac2

namespace Jac8

/-! ### Harmonic functions -/

/-- The function `S_j = 2 ∑_{t>j} E_t + κ_j A_j + κ_{j+1} A_{j+1}`, harmonic modulo `8`. -/
def SZ (m e j : ℕ) : ℕ → Bool → ℤ := fun i s =>
  (if j < i then 2 else 0) + (if i = j ∨ i = j + 1 then
    (if (0 < i ∧ i + 1 < m) ∨ chEd m e i then (if s then -1 else 1) else (if s then -2 else 2))
    else 0)

set_option maxHeartbeats 1000000 in
theorem SZ_harm (m e j : ℕ) (hm : 2 ≤ m) (hj : j + 1 < m) (x : Fin m × Bool) :
    (8 : ℤ) ∣ lap (chain m e) (ofZ (SZ m e j)) x := by
  obtain ⟨⟨i, hi⟩, s⟩ := x
  rw [lap_chain]
  simp only [SZ, chEd]
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] <;>
  omega

/-- The function `∑ t E_t + A_0 + A_{m-1}`, harmonic modulo `4` for `e = 0`. -/
def TZ (m : ℕ) : ℕ → Bool → ℤ := fun i s =>
  (i : ℤ) + (if i = 0 ∨ i + 1 = m then (if s then -1 else 1) else 0)

theorem TZ_harm (m : ℕ) (hm : 2 ≤ m) (x : Fin m × Bool) :
    (4 : ℤ) ∣ lap (chain m 0) (ofZ (TZ m)) x := by
  obtain ⟨⟨i, hi⟩, s⟩ := x
  rw [lap_chain]
  simp only [TZ, chEd]
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] <;>
  omega

/-- The function `E_0`, harmonic modulo `2`. -/
def E0Z : ℕ → Bool → ℤ := fun i _ => if i = 0 then 1 else 0

theorem E0Z_harm (m e : ℕ) (hm : 2 ≤ m) (x : Fin m × Bool) :
    (2 : ℤ) ∣ lap (chain m e) (ofZ E0Z) x := by
  obtain ⟨⟨i, hi⟩, s⟩ := x
  rw [lap_chain]
  simp only [E0Z, chEd]
  omega

/-- The indicator of the `x_t` with `t` even, harmonic modulo `2` for `e = 0` and `m` odd. -/
def XeZ : ℕ → Bool → ℤ := fun i s => if s then 0 else (if i % 2 = 0 then 1 else 0)

theorem XeZ_harm (m : ℕ) (hm : 2 ≤ m) (hodd : m % 2 = 1) (x : Fin m × Bool) :
    (2 : ℤ) ∣ lap (chain m 0) (ofZ XeZ) x := by
  obtain ⟨⟨i, hi⟩, s⟩ := x
  rw [lap_chain]
  simp only [XeZ, chEd]
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] <;>
  omega

/-- The indicator of the `x_t`, harmonic modulo `2` for `e = 2`. -/
def XaZ : ℕ → Bool → ℤ := fun _ s => if s then 0 else 1

theorem XaZ_harm (m : ℕ) (hm : 2 ≤ m) (x : Fin m × Bool) :
    (2 : ℤ) ∣ lap (chain m 2) (ofZ XaZ) x := by
  obtain ⟨⟨i, hi⟩, s⟩ := x
  rw [lap_chain]
  simp only [XaZ, chEd]
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] <;>
  omega

/-- The function `A_0`, harmonic modulo `4` for `e ≥ 1`. -/
def A0Z : ℕ → Bool → ℤ := fun i s => if i = 0 then (if s then -1 else 1) else 0

theorem A0Z_harm (m e : ℕ) (hm : 2 ≤ m) (he : 1 ≤ e) (x : Fin m × Bool) :
    (4 : ℤ) ∣ lap (chain m e) (ofZ A0Z) x := by
  obtain ⟨⟨i, hi⟩, s⟩ := x
  rw [lap_chain]
  simp only [A0Z, chEd]
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] <;>
  omega

/-- The function `∑ e_{x_t} + ∑ ρ_t E_t` with `ρ = (0,1,1,0,0,1,1,0,…)`, harmonic modulo `4`
for `e = 2` and `m` even. -/
def WZ : ℕ → Bool → ℤ := fun i s =>
  (if s then 0 else 1) + (if i % 4 = 1 ∨ i % 4 = 2 then 1 else 0)

theorem WZ_harm (m : ℕ) (hm : 2 ≤ m) (heven : m % 2 = 0) (x : Fin m × Bool) :
    (4 : ℤ) ∣ lap (chain m 2) (ofZ WZ) x := by
  obtain ⟨⟨i, hi⟩, s⟩ := x
  rw [lap_chain]
  simp only [WZ, chEd]
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] <;>
  omega

/-- Unfold the coordinate functions and finish by linear arithmetic. -/
macro "chain_par" : tactic => `(tactic|
  (simp only [Sum.elim_inl, Sum.elim_inr, ofZ_apply, SZ, TZ, E0Z, XeZ, XaZ, A0Z, WZ, chEd,
    Int.odd_iff, Int.even_iff, Fin.val_mk, one_ne_zero, decide_eq_true_eq,
    true_or, or_true, true_and, and_true, false_or, or_false, false_and, and_false,
    ite_true, ite_false, Bool.false_eq_true] <;> omega))

/-- Simplify a hypothesis about ranks. -/
macro "chain_hyp" h:ident : tactic => `(tactic|
  try simp only [Sum.elim_inl, Sum.elim_inr, Fin.val_mk, one_ne_zero, ite_true, ite_false] at $h:ident)

theorem pow_grp (h a u t : ℕ) (ht : t = 3 * h + 2 * a + u) : 2 ^ t = 8 ^ h * 4 ^ a * 2 ^ u := by
  subst ht
  rw [pow_add, pow_add, pow_mul, pow_mul]
  norm_num

end Jac8
