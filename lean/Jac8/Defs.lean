/-
  Jacobians of simple graphs of exponent dividing eight.
  Definitions and the statements that connect the parts of the proof.
-/
import Mathlib

namespace Jac8

variable {V : Type*} [Fintype V]

/-! ### The Laplacian and the Jacobian -/

/-- Integer vectors with coordinate sum zero. -/
def zeroSum (V : Type*) [Fintype V] : AddSubgroup (V → ℤ) where
  carrier := {w | ∑ x, w x = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *
    omega
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, Finset.sum_neg_distrib] at *
    omega

open Classical in
/-- The set of neighbours of `x`. -/
noncomputable def nbrs (G : SimpleGraph V) (x : V) : Finset V := Finset.univ.filter (G.Adj x)

@[simp] theorem mem_nbrs {G : SimpleGraph V} {x y : V} : y ∈ nbrs G x ↔ G.Adj x y := by
  simp [nbrs]

/-- The degree of `x`. -/
noncomputable def dg (G : SimpleGraph V) (x : V) : ℕ := (nbrs G x).card

/-- The Laplacian of `G` on integer functions: `(L z)(x) = ∑_{y ∼ x} (z x - z y)`. -/
noncomputable def lap (G : SimpleGraph V) : (V → ℤ) →+ (V → ℤ) where
  toFun z x := ∑ y ∈ nbrs G x, (z x - z y)
  map_zero' := by funext x; simp
  map_add' z w := by
    funext x
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring

theorem lap_apply (G : SimpleGraph V) (z : V → ℤ) (x : V) :
    lap G z x = ∑ y ∈ nbrs G x, (z x - z y) := rfl

/-- The image of the Laplacian, as a subgroup of the zero-sum vectors. -/
noncomputable def lapSub (G : SimpleGraph V) : AddSubgroup (zeroSum V) :=
  (lap G).range.addSubgroupOf (zeroSum V)

/-- The Jacobian of `G`: zero-sum integer vectors modulo the image of the Laplacian. -/
abbrev Jac (G : SimpleGraph V) : Type _ := zeroSum V ⧸ lapSub G

/-- The Jacobian is annihilated by `8`. -/
def Killed8 (G : SimpleGraph V) : Prop := ∀ x : Jac G, (8 : ℕ) • x = 0

open Classical in
/-- The vector `8 (e_p - e_q)`. -/
noncomputable def dipole (p q : V) : V → ℤ :=
  fun x => (if x = p then 8 else 0) - (if x = q then 8 else 0)

omit [Fintype V] in
theorem dipole_apply [DecidableEq V] (p q x : V) :
    dipole p q x = (if x = p then 8 else 0) - (if x = q then 8 else 0) := by
  unfold dipole
  split_ifs <;> rfl

/-- For all `p, q` there is an integer vector `z` with `L z = 8 (e_p - e_q)`. -/
def Pot8 (G : SimpleGraph V) : Prop := ∀ p q : V, ∃ z : V → ℤ, lap G z = dipole p q

/-- `G` is `2`-connected: it has at least three vertices, and for every vertex `v` any two
vertices other than `v` are joined by a walk that avoids `v`. -/
def TwoConn (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ ∀ v x y : V, x ≠ v → y ≠ v → ∃ p : G.Walk x y, v ∉ p.support

/-! ### The graphs of the classification -/

/-- The chain `Γ_m^e` on `Fin m × Bool`. The vertex `(i, false)` is `x_{i+1}` and `(i, true)`
is `y_{i+1}`. Consecutive layers are completely joined; the first layer carries an edge if
`1 ≤ e` and the last layer carries an edge if `2 ≤ e`. -/
def chain (m e : ℕ) : SimpleGraph (Fin m × Bool) where
  Adj a b := (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val) ∨
    (a.1 = b.1 ∧ a.2 ≠ b.2 ∧ ((a.1.val = 0 ∧ 1 ≤ e) ∨ (a.1.val + 1 = m ∧ 2 ≤ e)))
  symm := ⟨by
    rintro a b (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h1.symm, h2.symm, by rw [← h1]; exact h3⟩⟩
  loopless := ⟨by
    rintro a (h | ⟨_, h2, _⟩)
    · omega
    · exact h2 rfl⟩

instance (m e : ℕ) : DecidableRel (chain m e).Adj := fun a b =>
  inferInstanceAs (Decidable ((a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val) ∨
    (a.1 = b.1 ∧ a.2 ≠ b.2 ∧ ((a.1.val = 0 ∧ 1 ≤ e) ∨ (a.1.val + 1 = m ∧ 2 ≤ e)))))

/-- Edges of `D`: the complete graph on `0,1,2,3` with every edge subdivided once. The
subdivision vertices are `4,…,9`. -/
def edgesD : List (Fin 10 × Fin 10) :=
  [(0, 4), (4, 1), (0, 5), (5, 2), (0, 6), (6, 3), (1, 7), (7, 2), (1, 8), (8, 3), (2, 9), (9, 3)]

/-- The graph `D`. -/
def graphD : SimpleGraph (Fin 10) where
  Adj a b := (a, b) ∈ edgesD ∨ (b, a) ∈ edgesD
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graphD.Adj := fun a b =>
  inferInstanceAs (Decidable ((a, b) ∈ edgesD ∨ (b, a) ∈ edgesD))

/-- Edges of `F`: the complete graph on `0,1,2,3` with the edge `01` replaced by the path
`0,4,5,1` and the edge `23` replaced by the path `2,6,7,3`. -/
def edgesF : List (Fin 8 × Fin 8) :=
  [(0, 4), (4, 5), (5, 1), (2, 6), (6, 7), (7, 3), (0, 2), (0, 3), (1, 2), (1, 3)]

/-- The graph `F`. -/
def graphF : SimpleGraph (Fin 8) where
  Adj a b := (a, b) ∈ edgesF ∨ (b, a) ∈ edgesF
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graphF.Adj := fun a b =>
  inferInstanceAs (Decidable ((a, b) ∈ edgesF ∨ (b, a) ∈ edgesF))

/-- The `2`-connected graphs of the classification. -/
def InList {W : Type*} (B : SimpleGraph W) : Prop :=
  Nonempty (B ≃g SimpleGraph.cycleGraph 4) ∨ Nonempty (B ≃g SimpleGraph.cycleGraph 8) ∨
  Nonempty (B ≃g (⊤ : SimpleGraph (Fin 8))) ∨ Nonempty (B ≃g graphD) ∨
  Nonempty (B ≃g graphF) ∨ ∃ m e : ℕ, 2 ≤ m ∧ e ≤ 2 ∧ Nonempty (B ≃g chain m e)

/-- The group `(ℤ/8)^h × (ℤ/4)^a × (ℤ/2)^u`. -/
abbrev grp (h a u : ℕ) : Type := (Fin h → ZMod 8) × (Fin a → ZMod 4) × (Fin u → ZMod 2)

/-! ### Standing notation of Sections 4–7 -/

/-- A `2`-connected graph `B` whose Jacobian is annihilated by `8` (in the form `Pot8`),
together with a vertex `v` of maximum degree. -/
structure Setup (V : Type*) [Fintype V] where
  B : SimpleGraph V
  two : TwoConn B
  pot8 : Pot8 B
  v : V
  hmax : ∀ x, dg B x ≤ dg B v

open Classical in
/-- The integer potential with `L z = 8 (e_i - e_v)` and `z v = 0`. -/
noncomputable def pot (G : SimpleGraph V) (i v : V) : V → ℤ :=
  if h : ∃ z : V → ℤ, lap G z = dipole i v ∧ z v = 0 then h.choose else 0

namespace Setup

variable (S : Setup V)

/-- The boundary `N = N(v)`. -/
noncomputable def N : Finset V := nbrs S.B S.v

open Classical in
/-- The interior `U = V ∖ ({v} ∪ N)`. -/
noncomputable def U : Finset V := Finset.univ.filter fun x => x ≠ S.v ∧ ¬ S.B.Adj S.v x

@[simp] theorem mem_N {x : V} : x ∈ S.N ↔ S.B.Adj S.v x := by simp [N]

@[simp] theorem mem_U {x : V} : x ∈ S.U ↔ x ≠ S.v ∧ ¬ S.B.Adj S.v x := by simp [U]

/-- The degree `d` of `v`. -/
noncomputable def d : ℕ := dg S.B S.v

/-- The potential `f_i`; `f i x` is the entry `H_{x i}` of `H = 8 L_v⁻¹`. -/
noncomputable def f (i : V) : V → ℤ := pot S.B i S.v

/-- The boundary matrix `M_{ij} = f_j(i)`. -/
noncomputable def M (i j : V) : ℤ := S.f j i

/-- The graph induced on the interior, as a graph on `V`; its connected components inside
`U` are the *components* of the paper. -/
def IG : SimpleGraph V where
  Adj x y := S.B.Adj x y ∧ x ∈ S.U ∧ y ∈ S.U
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => S.B.loopless.irrefl x h.1⟩

/-- The component of the interior vertex `x` touches `i`. -/
def Touches (x i : V) : Prop := ∃ y, S.IG.Reachable x y ∧ S.B.Adj y i

open Classical in
/-- Harmonic measure: `p i j = [i = j]` on the boundary, and `x ↦ p x j` is harmonic at every
interior vertex. -/
def IsHarmMeasure (p : V → V → ℚ) : Prop :=
  (∀ i ∈ S.N, ∀ j ∈ S.N, p i j = if i = j then 1 else 0) ∧
  (∀ x ∈ S.U, ∀ j ∈ S.N, (dg S.B x : ℚ) * p x j = ∑ y ∈ nbrs S.B x, p y j)

open Classical in
/-- The harmonic measure `p x i` (the entry `P_{x i}` for `x ∈ U`). -/
noncomputable def p : V → V → ℚ :=
  if h : ∃ p : V → V → ℚ, S.IsHarmMeasure p then h.choose else fun _ _ => 0

open Classical in
/-- The conductance `c_{ij} = [i ∼ j] + ∑_{x ∈ U, x ∼ i} p_{x j}`. -/
noncomputable def c (i j : V) : ℚ :=
  (if S.B.Adj i j then 1 else 0) + ∑ x ∈ (nbrs S.B i).filter (· ∈ S.U), S.p x j

/-- Lemmas 4.1 and 4.2, and the fact that every component touches two boundary vertices. -/
structure PotFacts : Prop where
  lap_f : ∀ i, lap S.B (S.f i) = dipole i S.v
  f_v : ∀ i, S.f i S.v = 0
  f_symm : ∀ i j, S.f i j = S.f j i
  f_bounds : ∀ i x, i ≠ S.v → x ≠ i → x ≠ S.v → 1 ≤ S.f i x ∧ S.f i x ≤ S.f i i - 1
  f_sum : ∀ x, x ≠ S.v → ∑ j ∈ S.N, S.f j x = 8
  f_energy : ∀ i, ∑ x, ∑ y ∈ nbrs S.B x, (S.f i x - S.f i y) ^ 2 = 16 * S.f i i
  d_le : S.d ≤ 7
  d_seven : S.d = 7 → Nonempty (S.B ≃g (⊤ : SimpleGraph (Fin 8)))
  M_diag : S.d ≤ 6 → ∀ i ∈ S.N, 3 ≤ S.M i i ∧ S.M i i ≤ 9 - (S.d : ℤ)
  touches_two : ∀ x ∈ S.U, ∃ i ∈ S.N, ∃ j ∈ S.N, i ≠ j ∧ S.Touches x i ∧ S.Touches x j

open Classical in
/-- Lemmas 4.3 and 4.4. -/
structure HarmFacts : Prop where
  p_isHarm : S.IsHarmMeasure S.p
  p_nonneg : ∀ x ∈ S.U, ∀ i ∈ S.N, 0 ≤ S.p x i
  p_sum : ∀ x ∈ S.U, ∑ i ∈ S.N, S.p x i = 1
  p_pos_iff : ∀ x ∈ S.U, ∀ i ∈ S.N, (0 < S.p x i ↔ S.Touches x i)
  /-- A function harmonic on the component of `x₀` is determined there by its boundary values. -/
  dirichlet : ∀ (g : V → ℚ) (x₀ : V), x₀ ∈ S.U →
    (∀ y, S.IG.Reachable x₀ y → (dg S.B y : ℚ) * g y = ∑ z ∈ nbrs S.B y, g z) →
    g x₀ = ∑ i ∈ S.N, S.p x₀ i * g i
  /-- `H[U,N] = P M`. -/
  f_eq_pM : ∀ x ∈ S.U, ∀ j ∈ S.N, (S.f j x : ℚ) = ∑ i ∈ S.N, S.p x i * S.M i j
  /-- Mixed integrality (4.1). -/
  mixed : ∀ x ∈ S.U, ∀ y ∈ S.U, ¬ S.IG.Reachable x y →
    ∑ i ∈ S.N, ∑ j ∈ S.N, S.p x i * S.M i j * S.p y j = S.f y x
  /-- `(L_N - Cᵀ P) M = 8 I`. -/
  cond_identity : ∀ i ∈ S.N, ∀ j ∈ S.N,
    ((dg S.B i : ℚ) - ∑ x ∈ (nbrs S.B i).filter (· ∈ S.U), S.p x i) * S.M i j
      - ∑ l ∈ S.N.erase i, S.c i l * S.M l j = if i = j then 8 else 0
  /-- (4.3). -/
  cond_sum : ∀ i ∈ S.N, ∑ l ∈ S.N.erase i, S.c i l
      = (dg S.B i : ℚ) - 1 - ∑ x ∈ (nbrs S.B i).filter (· ∈ S.U), S.p x i

/-! ### Section 5 -/

open Classical in
/-- The weights `w_{ij} = M_{ij} - 1` form a unit matching. -/
def UnitMatching : Prop := ∀ i ∈ S.N, ∑ j ∈ S.N.erase i, (S.M i j - 1) ≤ 1

/-- `{i, j}` is a matched pair. -/
def Matched (i j : V) : Prop := i ∈ S.N ∧ j ∈ S.N ∧ i ≠ j ∧ S.M i j = 2

/-- `i` and `j` lie in the same class. -/
def SameClass (i j : V) : Prop := i = j ∨ S.Matched i j

open Classical in
/-- `d = 3` and, for a suitable numbering of `N`, `(M₁₂, M₁₃, M₂₃) = (a, b, c)`. -/
def Shape (a b c : ℤ) : Prop :=
  ∃ i₁ i₂ i₃ : V, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧ S.N = {i₁, i₂, i₃} ∧
    S.M i₁ i₂ = a ∧ S.M i₁ i₃ = b ∧ S.M i₂ i₃ = c

/-- The assumptions in force after Lemmas 5.1 and 5.3. -/
structure Std : Prop where
  d_ge : 3 ≤ S.d
  d_le : S.d ≤ 6
  unit : S.UnitMatching
  no5 : S.d = 5 → ∀ i j, ¬ S.Matched i j

/-- `t` is a vertex of the crossing component `T` of Proposition 5.4. -/
structure IsCross (t : V) : Prop where
  mem : t ∈ S.U
  touches_all : ∀ i ∈ S.N, S.Touches t i
  unique : ∀ x ∈ S.U, ∀ i ∈ S.N, ∀ j ∈ S.N, ¬ S.SameClass i j →
    S.Touches x i → S.Touches x j → S.IG.Reachable t x
  nbr_unique : ∀ i ∈ S.N, ∃! x, S.B.Adj i x ∧ S.IG.Reachable t x
  nbr_p : ∀ i ∈ S.N, ∀ x, S.B.Adj i x → S.IG.Reachable t x →
    ∀ j ∈ S.N, ¬ S.SameClass i j → S.p x j = 1 / (8 - (S.d : ℚ))
  other : ∀ x ∈ S.U, ¬ S.IG.Reachable t x →
    ∃ i j, S.Matched i j ∧ ∀ l ∈ S.N, (S.Touches x l ↔ l = i ∨ l = j)

open Classical in
/-- Equations (5.3), (5.4) and Proposition 5.4. -/
structure Sec5Facts : Prop where
  M_off : ∀ i ∈ S.N, ∀ j ∈ S.N, i ≠ j → S.M i j = if S.Matched i j then 2 else 1
  M_diag : ∀ i ∈ S.N, S.M i i = if ∃ j, S.Matched i j then 8 - (S.d : ℤ) else 9 - (S.d : ℤ)
  c_diff : ∀ i ∈ S.N, ∀ j ∈ S.N, ¬ S.SameClass i j → S.c i j = 1 / (8 - (S.d : ℚ))
  c_matched : ∀ i j, S.Matched i j →
    S.c i j = 1 / (8 - (S.d : ℚ)) + 8 / ((8 - (S.d : ℚ)) * (6 - (S.d : ℚ)))
  f_eq : ∀ x ∈ S.U, ∀ j ∈ S.N,
    (S.f j x : ℚ) = 1 + ∑ i ∈ S.N, S.p x i * ((S.M i j : ℚ) - 1)
  touch_pair : ∀ x ∈ S.U, ∀ i j, S.Matched i j → S.Touches x i → S.Touches x j
  f_ge_two : ∀ x ∈ S.U, ∀ j ∈ S.N, S.Touches x j → 2 ≤ S.f j x
  cross : ∃ t, S.IsCross t
  nonadj : ∀ i ∈ S.N, ∀ j ∈ S.N, ¬ S.SameClass i j → ¬ S.B.Adj i j
  d_le_four : S.d ≤ 4

end Setup

/-! ### The local structure at a vertex of degree four (Lemma 6.1) -/

open Classical in
/-- The side `{s, s'}` of the centre `{w, w'}` is of type (α), (β) or (γ). -/
def SideType (G : SimpleGraph V) (w w' s s' : V) : Prop :=
  (nbrs G s = {w, w'} ∧ nbrs G s' = {w, w'}) ∨
  (nbrs G s = {w, w', s'} ∧ nbrs G s' = {w, w', s}) ∨
  (∃ y y' : V, y ≠ y' ∧ y ≠ w ∧ y ≠ w' ∧ y' ≠ w ∧ y' ≠ w' ∧ ¬ G.Adj w y ∧ ¬ G.Adj w y' ∧
    nbrs G s = {w, w', y, y'} ∧ nbrs G s' = {w, w', y, y'})

open Classical in
/-- The conclusion of Lemma 6.1 at the vertex `w`. -/
def Local4 (G : SimpleGraph V) (w : V) : Prop :=
  ∃ w' s₁ s₁' s₂ s₂' : V,
    w' ≠ w ∧ nbrs G w' = nbrs G w ∧ (∀ w'', w'' ≠ w → nbrs G w'' = nbrs G w → w'' = w') ∧
    s₁ ≠ s₁' ∧ s₂ ≠ s₂' ∧ s₁ ≠ s₂ ∧ s₁ ≠ s₂' ∧ s₁' ≠ s₂ ∧ s₁' ≠ s₂' ∧
    nbrs G w = {s₁, s₁', s₂, s₂'} ∧
    SideType G w w' s₁ s₁' ∧ SideType G w w' s₂ s₂' ∧
    (∀ a ∈ ({s₁, s₁'} : Finset V), ∀ b ∈ ({s₂, s₂'} : Finset V),
      ∀ p : G.Walk a b, w ∈ p.support ∨ w' ∈ p.support)

end Jac8
