/-
  Proposition 3.1: the Jacobians of the cycles, of the complete graphs, and of the graphs
  `D` and `F`.
-/
import Jac8.Basic

namespace Jac8

/-! All auxiliary declarations live in the namespace `Jac8.SmallJac`; the statements used by the
other parts are restated in `Jac8` at the end of the file. -/

namespace SmallJac

/-! ### Homomorphisms given by weights -/

section Weights

variable {V : Type*} [Fintype V] {A : Type*} [AddCommGroup A]

/-- The homomorphism `w ↦ ∑ x, w x • c x`. -/
def wt (c : V → A) : zeroSum V →+ A where
  toFun w := ∑ x, (w : V → ℤ) x • c x
  map_zero' := by simp
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]

theorem wt_apply (c : V → A) (w : zeroSum V) : wt c w = ∑ x, (w : V → ℤ) x • c x := rfl

theorem wt_unitDipole [DecidableEq V] (c : V → A) (p q : V) : wt c (unitDipole p q) = c p - c q := by
  simp only [wt_apply, unitDipole, sub_smul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single p]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hb; simp [hb]
    · simp

/-- Harmonic weights kill the image of the Laplacian. -/
theorem wt_lapZ [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → A)
    (hc : ∀ x, ∑ y, (if G.Adj x y then c x - c y else 0) = 0) (z : V → ℤ) :
    wt c (lapZ G z) = 0 := by
  rw [wt_apply]
  simp only [lapZ_coe, lap_apply', Finset.sum_smul, ite_smul, zero_smul, sub_smul]
  have h1 : ∀ x, ∑ y, (if G.Adj x y then z x • c x - z y • c x else 0)
      = ∑ y, (if G.Adj x y then z x • c x else 0) - ∑ y, (if G.Adj x y then z y • c x else 0) := by
    intro x
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  simp only [h1, Finset.sum_sub_distrib]
  have h2 : ∑ x, ∑ y, (if G.Adj x y then z y • c x else 0)
      = ∑ x, ∑ y, (if G.Adj x y then z x • c y else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [G.adj_comm y x]
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  have h3 : ∀ y, ((if G.Adj x y then z x • c x else 0) - (if G.Adj x y then z x • c y else 0))
      = z x • (if G.Adj x y then c x - c y else 0) := by
    intro y; split_ifs <;> simp [smul_sub]
  simp only [h3, ← Finset.smul_sum, hc, smul_zero]

end Weights

/-! ### Certificates for concrete graphs -/

section Cert

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Laplacian matrix. -/
def lapMat (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℤ :=
  fun x y => (if x = y then ∑ y', (if G.Adj x y' then (1 : ℤ) else 0) else 0)
    - (if G.Adj x y then 1 else 0)

theorem lapMat_mulVec (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℤ) :
    (lapMat G).mulVec z = lap G z := by
  funext x
  rw [lap_apply']
  simp only [Matrix.mulVec, dotProduct, lapMat, sub_mul, Finset.sum_sub_distrib, ite_mul,
    zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

/-- A Smith normal form certificate determines the Jacobian. -/
theorem jac_cert {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ι → ℕ) (R : Matrix ι V ℤ) (Gm Y : Matrix V ι ℤ) (W : Matrix V V ℤ) (e : V → ℤ)
    (hRL : ∀ i y, (d i : ℤ) ∣ (R * lapMat G) i y)
    (hG0 : ∀ j, ∑ x, Gm x j = 0)
    (hRG : ∀ i j, (d i : ℤ) ∣ (R * Gm) i j - (if i = j then 1 else 0))
    (hLY : ∀ x j, (lapMat G * Y) x j = Gm x j * d j)
    (hW : ∀ x y, (lapMat G * W) x y + (Gm * R) x y + e x = if x = y then 1 else 0) :
    Nonempty (Jac G ≃+ ((i : ι) → ZMod (d i))) := by
  let φ : zeroSum V →+ ((i : ι) → ZMod (d i)) :=
    { toFun := fun w i => ((R.mulVec (w : V → ℤ) i : ℤ) : ZMod (d i))
      map_zero' := by funext i; simp
      map_add' := fun a b => by funext i; simp [Matrix.mulVec_add] }
  have hφ : ∀ w i, φ w i = ((R.mulVec (w : V → ℤ) i : ℤ) : ZMod (d i)) := fun _ _ => rfl
  refine ⟨Jac.equivOfKer G φ ?_ ?_ ?_⟩
  · intro t
    choose tv htv using fun i => ZMod.intCast_surjective (t i)
    have hmem : Gm.mulVec tv ∈ zeroSum V := by
      rw [mem_zeroSum]
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_mul, hG0, zero_mul]
    refine ⟨⟨Gm.mulVec tv, hmem⟩, ?_⟩
    funext i
    rw [hφ, ← htv i, ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp only [Matrix.mulVec_mulVec]
    have : tv i - (R * Gm).mulVec tv i = - ∑ j, ((R * Gm) i j - (if i = j then 1 else 0)) * tv j := by
      simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    rw [this]
    exact (Finset.dvd_sum fun j _ => Dvd.dvd.mul_right (hRG i j) _).neg_right
  · intro z
    funext i
    rw [hφ, lapZ_coe, ← lapMat_mulVec, Matrix.mulVec_mulVec, Pi.zero_apply,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Finset.dvd_sum fun y _ => Dvd.dvd.mul_right (hRL i y) _
  · intro w hw
    have hdvd : ∀ i, (d i : ℤ) ∣ R.mulVec (w : V → ℤ) i := by
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hφ, hw, Pi.zero_apply]
    choose k hk using hdvd
    have hw0 : ∑ x, (w : V → ℤ) x = 0 := w.2
    refine ⟨W.mulVec (w : V → ℤ) + Y.mulVec k, ?_⟩
    rw [← lapMat_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    funext x
    have h1 : (lapMat G * W).mulVec (w : V → ℤ) x
        = (w : V → ℤ) x - (Gm * R).mulVec (w : V → ℤ) x := by
      have : ∀ y, (lapMat G * W) x y = (if x = y then 1 else 0) - (Gm * R) x y - e x := by
        intro y; rw [← hW x y]; ring
      simp only [Matrix.mulVec, dotProduct, this, sub_mul, Finset.sum_sub_distrib, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← Finset.mul_sum, hw0, mul_zero, sub_zero]
    have h2 : (lapMat G * Y).mulVec k x = (Gm * R).mulVec (w : V → ℤ) x := by
      have h3 : (Gm * R).mulVec (w : V → ℤ) x = Gm.mulVec (R.mulVec (w : V → ℤ)) x := by
        rw [Matrix.mulVec_mulVec]
      rw [h3]
      have h4 : R.mulVec (w : V → ℤ) = fun j => (d j : ℤ) * k j := funext hk
      rw [h4]
      simp only [Matrix.mulVec, dotProduct, hLY]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Pi.add_apply, h1, h2]; ring

end Cert

/-! ### The graphs `D` and `F` -/

/-- The orders of the cyclic factors of `Jac D`. -/
def dD : Fin 3 → ℕ := ![8, 8, 2]

def RD : Matrix (Fin 3) (Fin 10) ℤ :=
  !![0, -2, 0, 2, -1, 0, 1, -1, 4, 1;
    0, -2, -2, 4, -1, -1, 2, -2, -3, -3;
    0, 0, 0, 0, 1, 0, 1, 0, 1, 0]

def GD : Matrix (Fin 10) (Fin 3) ℤ :=
  !![2, 1, -2;
    0, 0, 0;
    0, 0, 0;
    0, 0, 0;
    0, 0, -1;
    -3, -1, 4;
    0, 0, 0;
    0, 0, 0;
    0, 0, 0;
    1, 0, -1]

def YD : Matrix (Fin 10) (Fin 3) ℤ :=
  !![0, 0, 0;
    -2, -2, 0;
    -6, -4, 2;
    0, -2, 0;
    -1, -1, -1;
    -15, -6, 5;
    0, -1, 0;
    -4, -3, 1;
    -1, -2, 0;
    1, -3, 0]

def WD : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 2, 0, 0, 1, 0, 1, 0;
    0, -2, 0, 4, -2, 0, 1, -1, 1, 0;
    0, 0, 0, 2, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 1, 0, 1, 0, 1, 0;
    0, -5, -1, 7, -5, 0, 1, -3, 3, 0;
    0, 0, 0, 1, 0, 0, 1, 0, 0, 0;
    0, -1, 0, 3, -1, 0, 1, 0, 1, 0;
    0, 0, 0, 2, 0, 0, 1, 0, 1, 0;
    0, 0, 0, 2, 0, 0, 1, 0, -1, 0]

theorem graphD_jac' : Nonempty (Jac graphD ≃+ ((i : Fin 3) → ZMod (dD i))) :=
  jac_cert graphD dD RD GD YD WD (fun x => if x = 0 then 1 else 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

def RF : Matrix (Fin 2) (Fin 8) ℤ :=
  !![0, 3, -2, 1, 1, 2, -1, 0;
    0, 2, 1, 1, -2, 4, 1, 1]

def GF : Matrix (Fin 8) (Fin 2) ℤ :=
  !![0, -1;
    0, 0;
    0, 0;
    0, 0;
    0, 0;
    0, 0;
    -1, 0;
    1, 1]

def YF : Matrix (Fin 8) (Fin 2) ℤ :=
  !![0, 0;
    0, 3;
    -1, 3;
    1, 4;
    0, 1;
    0, 2;
    -3, 6;
    3, 9]

def WF : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, -1, 0, 0;
    0, 0, 0, 0, 1, -1, 0, 0;
    0, -1, 0, 0, 1, -2, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, -1, 0, 2, -2, 0, 0;
    0, -3, 0, -1, 2, -5, 0, 0]

theorem graphF_jac' : Nonempty (Jac graphF ≃+ (Fin 2 → ZMod 8)) :=
  jac_cert graphF (fun _ => 8) RF GF YF WF (fun x => if x = 0 then 1 else 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-! ### Cycles -/

section Cycle

open SimpleGraph

variable (m : ℕ)

theorem cycle_sum {A : Type*} [AddCommGroup A] (f : Fin (m + 3) → A) (x : Fin (m + 3)) :
    ∑ y, (if (cycleGraph (m + 3)).Adj x y then f y else 0) = f (x - 1) + f (x + 1) := by
  have hne : x - 1 ≠ x + 1 := by
    intro h
    have h2 : (x - 1).val = (x + 1).val := congrArg Fin.val h
    rw [Fin.val_add_one, Fin.coe_sub_one] at h2
    have e0 : x = 0 ↔ x.val = 0 := by rw [Fin.ext_iff]; rfl
    have e1 : x = Fin.last (m + 2) ↔ x.val = m + 2 := by rw [Fin.ext_iff]; rfl
    simp only [e0, e1] at h2
    split_ifs at h2 <;> omega
  have h1 : ∀ y, (if (cycleGraph (m + 3)).Adj x y then f y else 0)
      = (if y = x - 1 then f y else 0) + (if y = x + 1 then f y else 0) := by
    intro y
    by_cases h1 : y = x - 1
    · subst h1
      have : x - (x - 1) = 1 := by abel
      rw [ite_eq_left (cycleGraph_adj.2 (Or.inl this)), ite_eq_left rfl, ite_eq_right hne, add_zero]
    · by_cases h2 : y = x + 1
      · subst h2
        have : x + 1 - x = 1 := by abel
        rw [ite_eq_left (cycleGraph_adj.2 (Or.inr this)), ite_eq_left rfl, ite_eq_right h1,
          zero_add]
      · have : ¬ (cycleGraph (m + 3)).Adj x y := by
          rw [cycleGraph_adj]
          rintro (h | h)
          · exact h1 (by rw [← h]; abel)
          · exact h2 (by rw [← h]; abel)
        rw [ite_eq_right this, ite_eq_right h1, ite_eq_right h2, add_zero]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem lap_cycle (z : Fin (m + 3) → ℤ) (x : Fin (m + 3)) :
    lap (cycleGraph (m + 3)) z x = (z x - z (x - 1)) + (z x - z (x + 1)) := by
  rw [lap_apply']
  exact cycle_sum m (fun y => z x - z y) x

/-- The weights `i ↦ i mod n` on the cycle. -/
def cycW : Fin (m + 3) → ZMod (m + 3) := fun x => (x.val : ZMod (m + 3))

theorem cycW_add_one (x : Fin (m + 3)) : cycW m (x + 1) = cycW m x + 1 := by
  unfold cycW
  rw [Fin.val_add_one]
  split_ifs with h
  · subst h
    have : ((m + 2 : ℕ) : ZMod (m + 3)) + 1 = ((m + 3 : ℕ) : ZMod (m + 3)) := by
      push_cast; ring
    rw [Fin.val_last, this, ZMod.natCast_self, Nat.cast_zero]
  · push_cast; rfl

theorem cycW_sub_one (x : Fin (m + 3)) : cycW m (x - 1) = cycW m x - 1 := by
  have := cycW_add_one m (x - 1)
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem cycW_harm (x : Fin (m + 3)) :
    ∑ y, (if (cycleGraph (m + 3)).Adj x y then cycW m x - cycW m y else 0) = 0 := by
  rw [cycle_sum m (fun y => cycW m x - cycW m y) x, cycW_add_one, cycW_sub_one]
  ring

theorem cycle_ker (w : zeroSum (Fin (m + 3))) (hw : wt (cycW m) w = 0) :
    ∃ z, lap (cycleGraph (m + 3)) z = (w : Fin (m + 3) → ℤ) := by
  have hw0 : ∑ x, (w : Fin (m + 3) → ℤ) x = 0 := w.2
  have hdvd : ((m + 3 : ℕ) : ℤ) ∣ ∑ x : Fin (m + 3), (x.val : ℤ) * (w : Fin (m + 3) → ℤ) x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [wt_apply] at hw
    rw [← hw]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [cycW, zsmul_eq_mul, mul_comm]
  obtain ⟨b, hb⟩ := hdvd
  let Wf : ℕ → ℤ := fun j => if h : j < m + 3 then (w : Fin (m + 3) → ℤ) ⟨j, h⟩ else 0
  let Af : ℕ → ℤ := fun i => ∑ j ∈ Finset.range i, Wf j
  let Bf : ℕ → ℤ := fun i => ∑ j ∈ Finset.range i, (j : ℤ) * Wf j
  let Z : ℕ → ℤ := fun i => - (i : ℤ) * b - i * Af i + Bf i
  have hWf : ∀ x : Fin (m + 3), Wf x.val = (w : Fin (m + 3) → ℤ) x := fun x => by simp [Wf]
  have hA : Af (m + 3) = 0 := by
    simp only [Af]; rw [Finset.sum_range]; simp only [hWf]; exact hw0
  have hB : Bf (m + 3) = ((m + 3 : ℕ) : ℤ) * b := by
    simp only [Bf]; rw [Finset.sum_range]; simp only [hWf]; exact hb
  have hZ0 : Z 0 = 0 := by simp [Z, Af, Bf]
  have hZN : Z (m + 3) = 0 := by simp only [Z]; rw [hA, hB]; push_cast; ring
  have hrec : ∀ i, Z (i + 2) - 2 * Z (i + 1) + Z i = - Wf (i + 1) := by
    intro i
    simp only [Z, Af, Bf, Finset.sum_range_succ]
    push_cast; ring
  have hmain : ∀ x : Fin (m + 3), x ≠ 0 →
      lap (cycleGraph (m + 3)) (fun y => Z y.val) x = (w : Fin (m + 3) → ℤ) x := by
    intro x hx
    rw [lap_cycle]
    obtain ⟨i, hi⟩ : ∃ i, x.val = i + 1 :=
      ⟨x.val - 1, by have := Fin.val_ne_zero_iff.2 hx; omega⟩
    have h1 : (x - 1).val = i := by rw [Fin.coe_sub_one, ite_eq_right hx, hi]; rfl
    have h2 : Z (x + 1).val = Z (i + 2) := by
      rw [Fin.val_add_one]
      split_ifs with h
      · have : i + 2 = m + 3 := by rw [h, Fin.val_last] at hi; omega
        rw [this, hZ0, hZN]
      · rw [hi]
    show (Z x.val - Z (x - 1).val) + (Z x.val - Z (x + 1).val) = _
    rw [h1, h2, hi, ← hWf x, hi]
    linarith [hrec i]
  refine ⟨fun y => Z y.val, ?_⟩
  funext x
  by_cases hx : x = 0
  · have hs : ∑ y, (lap (cycleGraph (m + 3)) (fun y => Z y.val) y - (w : Fin (m + 3) → ℤ) y) = 0 := by
      rw [Finset.sum_sub_distrib, sum_lap, hw0, sub_zero]
    rw [Finset.sum_eq_single (0 : Fin (m + 3)) (fun y _ hy => by rw [hmain y hy, sub_self])
      (by simp)] at hs
    subst hx; linarith
  · exact hmain x hx

end Cycle

theorem cycle_jac (n : ℕ) (hn : 3 ≤ n) : Nonempty (Jac (SimpleGraph.cycleGraph n) ≃+ ZMod n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  refine ⟨Jac.equivOfKer _ (wt (cycW m)) ?_ ?_ (cycle_ker m)⟩
  · intro t
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective t
    refine ⟨k • unitDipole 1 0, ?_⟩
    rw [map_zsmul, wt_unitDipole]
    simp [cycW]
  · exact wt_lapZ _ _ (cycW_harm m)

/-! ### Complete graphs -/

section Complete

theorem lap_top (n : ℕ) (z : Fin n → ℤ) (x : Fin n) :
    lap (⊤ : SimpleGraph (Fin n)) z x = n * z x - ∑ y, z y := by
  rw [lap_apply']
  have : ∀ y, (if (⊤ : SimpleGraph (Fin n)).Adj x y then z x - z y else 0) = z x - z y := by
    intro y
    by_cases h : x = y
    · subst h; simp
    · simp [h]
  simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

variable (m : ℕ)

/-- The differences `w i - w (n - 1)` modulo `n`, for `i < n - 2`. -/
def topPhi : zeroSum (Fin (m + 2)) →+ (Fin m → ZMod (m + 2)) where
  toFun w i := (((w : Fin (m + 2) → ℤ) i.castSucc.castSucc
    - (w : Fin (m + 2) → ℤ) (Fin.last (m + 1)) : ℤ) : ZMod (m + 2))
  map_zero' := by funext i; simp
  map_add' a b := by funext i; simp; ring

theorem topPhi_apply (w : zeroSum (Fin (m + 2))) (i : Fin m) :
    topPhi m w i = (((w : Fin (m + 2) → ℤ) i.castSucc.castSucc
      - (w : Fin (m + 2) → ℤ) (Fin.last (m + 1)) : ℤ) : ZMod (m + 2)) := rfl

theorem complete_jac' :
    Nonempty (Jac (⊤ : SimpleGraph (Fin (m + 2))) ≃+ (Fin m → ZMod (m + 2))) := by
  refine ⟨Jac.equivOfKer _ (topPhi m) ?_ ?_ ?_⟩
  · intro t
    choose tv htv using fun i => ZMod.intCast_surjective (t i)
    let w : Fin (m + 2) → ℤ := Fin.snoc (Fin.snoc tv (- ∑ i, tv i)) 0
    have hw : w ∈ zeroSum _ := by
      rw [mem_zeroSum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp [w]
    refine ⟨⟨w, hw⟩, ?_⟩
    funext i
    rw [topPhi_apply]
    simp [w, htv]
  · intro z
    funext i
    rw [topPhi_apply, lapZ_coe, lap_top, lap_top, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨z i.castSucc.castSucc - z (Fin.last _), by push_cast; ring⟩
  · intro w hw
    have hw0 : ∑ x, (w : Fin (m + 2) → ℤ) x = 0 := w.2
    obtain ⟨b, hb⟩ : ∃ b, b = (w : Fin (m + 2) → ℤ) (Fin.last (m + 1)) := ⟨_, rfl⟩
    have h1 : ∀ i : Fin m, ((m + 2 : ℕ) : ℤ) ∣ (w : Fin (m + 2) → ℤ) i.castSucc.castSucc - b := by
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hb, ← topPhi_apply, hw, Pi.zero_apply]
    have h2 : ((m + 2 : ℕ) : ℤ) ∣ (w : Fin (m + 2) → ℤ) (Fin.last m).castSucc - b := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, ← hb] at hw0
      have : (w : Fin (m + 2) → ℤ) (Fin.last m).castSucc - b
          = - ∑ i : Fin m, ((w : Fin (m + 2) → ℤ) i.castSucc.castSucc - b)
            - ((m + 2 : ℕ) : ℤ) * b := by
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; linarith
      rw [this]
      exact dvd_sub ((Finset.dvd_sum fun i _ => h1 i).neg_right) (dvd_mul_right _ _)
    have h3 : ∀ x : Fin (m + 2), ((m + 2 : ℕ) : ℤ) ∣ (w : Fin (m + 2) → ℤ) x - b := by
      rw [Fin.forall_fin_succ']
      refine ⟨?_, by rw [hb, sub_self]; exact dvd_zero _⟩
      rw [Fin.forall_fin_succ']
      exact ⟨h1, h2⟩
    choose z hz using h3
    have hsum : ∑ x, z x = - b := by
      have : ((m + 2 : ℕ) : ℤ) * ∑ x, z x = ((m + 2 : ℕ) : ℤ) * (- b) := by
        rw [Finset.mul_sum]
        simp only [← hz, Finset.sum_sub_distrib, hw0, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      exact mul_left_cancel₀ (by positivity) this
    refine ⟨z, ?_⟩
    funext x
    rw [lap_top, hsum]
    linarith [hz x]

end Complete

theorem complete_jac (n : ℕ) (hn : 3 ≤ n) :
    Nonempty (Jac (⊤ : SimpleGraph (Fin n)) ≃+ (Fin (n - 2) → ZMod n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact complete_jac' m

/-! ### The groups `grp h a u` -/

/-- `(ℤ/8)^2 × ℤ/2` in the form `grp 2 0 1`. -/
def grpD : ((i : Fin 3) → ZMod (dD i)) ≃+ grp 2 0 1 where
  toFun f := (![f 0, f 1], 0, ![f 2])
  invFun g := fun i => match i with
    | 0 => g.1 0
    | 1 => g.1 1
    | 2 => g.2.2 0
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv g := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i; fin_cases i <;> rfl
    · funext i; exact i.elim0
    · funext i; fin_cases i; rfl
  map_add' f g := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i; fin_cases i <;> rfl
    · funext i; exact i.elim0
    · funext i; fin_cases i; rfl

/-- `(ℤ/8)^h` in the form `grp h 0 0`. -/
def grpH (h : ℕ) : (Fin h → ZMod 8) ≃+ grp h 0 0 :=
  haveI : Unique ((Fin 0 → ZMod 4) × (Fin 0 → ZMod 2)) :=
    ⟨⟨0⟩, fun _ => Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0)⟩
  AddEquiv.prodUnique.symm

/-- `ℤ/4` in the form `grp 0 1 0`. -/
def grpA : ZMod 4 ≃+ grp 0 1 0 :=
  ((AddEquiv.funUnique (Fin 1) (ZMod 4)).symm.trans
    (AddEquiv.prodUnique.symm : (Fin 1 → ZMod 4) ≃+ (Fin 1 → ZMod 4) × (Fin 0 → ZMod 2))).trans
    AddEquiv.uniqueProd.symm

theorem graphD_jac : Nonempty (Jac graphD ≃+ grp 2 0 1) :=
  graphD_jac'.map fun e => e.trans grpD

theorem graphF_jac : Nonempty (Jac graphF ≃+ grp 2 0 0) :=
  graphF_jac'.map fun e => e.trans (grpH 2)

theorem cycle4_jac : Nonempty (Jac (SimpleGraph.cycleGraph 4) ≃+ grp 0 1 0) :=
  (cycle_jac 4 (by norm_num)).map fun e => e.trans grpA

theorem cycle8_jac : Nonempty (Jac (SimpleGraph.cycleGraph 8) ≃+ grp 1 0 0) :=
  (cycle_jac 8 (by norm_num)).map fun e =>
    (e.trans (AddEquiv.funUnique (Fin 1) (ZMod 8)).symm).trans (grpH 1)

theorem K8_jac : Nonempty (Jac (⊤ : SimpleGraph (Fin 8)) ≃+ grp 6 0 0) :=
  (complete_jac 8 (by norm_num)).map fun e => e.trans (grpH 6)

theorem cycle_killed8_dvd (n : ℕ) (hn : 3 ≤ n) (h : Killed8 (SimpleGraph.cycleGraph n)) :
    n ∣ 8 := by
  obtain ⟨e⟩ := cycle_jac n hn
  have h1 : (8 : ℕ) • e.symm 1 = 0 := h _
  have h2 : (8 : ℕ) • (1 : ZMod n) = 0 := by
    have := congrArg e h1
    rwa [map_nsmul, e.apply_symm_apply, map_zero] at this
  rw [nsmul_one] at h2
  exact (ZMod.natCast_eq_zero_iff 8 n).1 h2

end SmallJac

/-! ### Proposition 3.1 -/

theorem cycle_jac (n : ℕ) (hn : 3 ≤ n) : Nonempty (Jac (SimpleGraph.cycleGraph n) ≃+ ZMod n) :=
  SmallJac.cycle_jac n hn

theorem complete_jac (n : ℕ) (hn : 3 ≤ n) :
    Nonempty (Jac (⊤ : SimpleGraph (Fin n)) ≃+ (Fin (n - 2) → ZMod n)) :=
  SmallJac.complete_jac n hn

theorem graphD_jac : Nonempty (Jac graphD ≃+ grp 2 0 1) := SmallJac.graphD_jac

theorem graphF_jac : Nonempty (Jac graphF ≃+ grp 2 0 0) := SmallJac.graphF_jac

theorem cycle4_jac : Nonempty (Jac (SimpleGraph.cycleGraph 4) ≃+ grp 0 1 0) := SmallJac.cycle4_jac

theorem cycle8_jac : Nonempty (Jac (SimpleGraph.cycleGraph 8) ≃+ grp 1 0 0) := SmallJac.cycle8_jac

theorem K8_jac : Nonempty (Jac (⊤ : SimpleGraph (Fin 8)) ≃+ grp 6 0 0) := SmallJac.K8_jac

theorem cycle_killed8_dvd (n : ℕ) (hn : 3 ≤ n) (h : Killed8 (SimpleGraph.cycleGraph n)) :
    n ∣ 8 :=
  SmallJac.cycle_killed8_dvd n hn h

end Jac8

#print axioms Jac8.cycle_jac
#print axioms Jac8.complete_jac
#print axioms Jac8.graphD_jac
#print axioms Jac8.graphF_jac
#print axioms Jac8.cycle4_jac
#print axioms Jac8.cycle8_jac
#print axioms Jac8.K8_jac
#print axioms Jac8.cycle_killed8_dvd
