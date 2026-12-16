/-
  The example of Remark 8.2: a 2-connected graph with Jacobian `(ℤ/2)^4 × ℤ/40`.
-/
import Jac8.SmallJac

namespace Jac8

/-! ### A criterion for 2-connectedness of a concrete graph -/

section Avoid

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One step of a search that avoids the vertex `v`. -/
def grow (v : V) (S : Finset V) : Finset V :=
  S ∪ Finset.univ.filter (fun z => z ≠ v ∧ ∃ y ∈ S, G.Adj y z)

theorem grow_reach (v r : V) (S : Finset V)
    (hS : ∀ x ∈ S, ∃ p : G.Walk r x, v ∉ p.support) :
    ∀ x ∈ grow G v S, ∃ p : G.Walk r x, v ∉ p.support := by
  intro x hx
  rcases Finset.mem_union.1 hx with h | h
  · exact hS x h
  · obtain ⟨hxv, y, hy, hadj⟩ := (Finset.mem_filter.1 h).2
    obtain ⟨p, hp⟩ := hS y hy
    refine ⟨p.concat hadj, ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append]
    rintro (h1 | h1)
    · exact hp h1
    · exact hxv (List.mem_singleton.1 h1).symm

theorem iterate_grow_reach (v r : V) (hr : r ≠ v) (n : ℕ) :
    ∀ x ∈ (grow G v)^[n] {r}, ∃ p : G.Walk r x, v ∉ p.support := by
  induction n with
  | zero =>
    intro x hx
    rw [Function.iterate_zero, id_eq, Finset.mem_singleton] at hx
    subst hx
    refine ⟨SimpleGraph.Walk.nil, ?_⟩
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton]
    exact fun h => hr h.symm
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact grow_reach G v r _ ih

/-- If, for every vertex `v`, the search from some vertex `r v ≠ v` reaches all vertices other
than `v` in `n` steps, then the graph is `2`-connected. -/
theorem twoConn_of_grow (h3 : 3 ≤ Fintype.card V) (r : V → V) (n : ℕ) (hr : ∀ v, r v ≠ v)
    (h : ∀ v x, x ≠ v → x ∈ (grow G v)^[n] {r v}) : TwoConn G := by
  refine ⟨h3, fun v x y hx hy => ?_⟩
  obtain ⟨p, hp⟩ := iterate_grow_reach G v (r v) (hr v) n x (h v x hx)
  obtain ⟨q, hq⟩ := iterate_grow_reach G v (r v) (hr v) n y (h v y hy)
  refine ⟨p.reverse.append q, fun hmem => ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at hmem
  rcases hmem with h1 | h1
  · exact hp h1
  · exact hq h1

end Avoid

/-! ### The graph of Remark 8.2 -/

/-- Edges of the graph of Remark 8.2: the vertices `0` and `1` are joined by the six paths
`0, i, 1` (`2 ≤ i ≤ 7`) of length two and by the path `0, 8, 9, 1` of length three. -/
def edgesT : List (Fin 10 × Fin 10) :=
  [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1),
    (7, 1), (0, 8), (8, 9), (9, 1)]

/-- The graph of Remark 8.2. -/
def graphT : SimpleGraph (Fin 10) where
  Adj a b := (a, b) ∈ edgesT ∨ (b, a) ∈ edgesT
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graphT.Adj := fun a b =>
  inferInstanceAs (Decidable ((a, b) ∈ edgesT ∨ (b, a) ∈ edgesT))

/-- The graph of Remark 8.2 is `2`-connected. -/
theorem graphT_twoConn : TwoConn graphT :=
  twoConn_of_grow graphT (by decide) (fun v => if v = 0 then 1 else 0) 3 (by decide)
    (by decide +kernel)

namespace Remark

/-- The orders of the cyclic factors. -/
def dT : Fin 5 → ℕ := ![40, 2, 2, 2, 2]

def RT : Matrix (Fin 5) (Fin 10) ℤ :=
  !![0, -2, -1, -1, 19, -1, -1, -1, -14, 12;
    0, 0, 0, 1, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 1, 1, 0, 0, 0, 0, 0]

def GT : Matrix (Fin 10) (Fin 5) ℤ :=
  !![1, 0, 0, 0, -7;
    0, 0, 0, 0, 0;
    -1, -1, -1, -1, 7;
    0, 0, 0, 0, 0;
    0, 0, 0, 0, 1;
    0, 1, 0, 0, 0;
    0, 0, 1, 0, 0;
    0, 0, 0, 1, 0;
    0, 0, 0, 0, 0;
    0, 0, 0, 0, -1]

def YT : Matrix (Fin 10) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 0;
    -6, 0, 0, 0, 2;
    -23, -1, -1, -1, 8;
    -3, 0, 0, 0, 1;
    -3, 0, 0, 0, 2;
    -3, 1, 0, 0, 1;
    -3, 0, 1, 0, 1;
    -3, 0, 0, 1, 1;
    -2, 0, 0, 0, 0;
    -4, 0, 0, 0, 0]

def WT : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 2, 0, 0, 0, -2, 2;
    0, -1, 0, -3, 7, 0, 0, 0, -8, 7;
    0, 0, 0, 0, 1, 0, 0, 0, -1, 1;
    0, 0, 0, -1, 1, 0, 0, 0, -1, 1;
    0, 0, 0, -1, 1, 0, 0, 0, -1, 1;
    0, 0, 0, -1, 1, 0, 0, 0, -1, 1;
    0, 0, 0, -1, 1, 0, 0, 0, -1, 1;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 2, 0, 0, 0, -1, 2]

theorem graphT_jac' : Nonempty (Jac graphT ≃+ ((i : Fin 5) → ZMod (dT i))) :=
  SmallJac.jac_cert graphT dT RT GT YT WT (fun x => if x = 0 then 1 else 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- `ℤ/40 × (ℤ/2)^4` in the form `(ℤ/2)^4 × ℤ/40`. -/
def grpT : ((i : Fin 5) → ZMod (dT i)) ≃+ (Fin 4 → ZMod 2) × ZMod 40 where
  toFun f := (![f 1, f 2, f 3, f 4], f 0)
  invFun g := fun i => match i with
    | 0 => g.2
    | 1 => g.1 0
    | 2 => g.1 1
    | 3 => g.1 2
    | 4 => g.1 3
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv g := by
    refine Prod.ext ?_ rfl
    funext i; fin_cases i <;> rfl
  map_add' f g := by
    refine Prod.ext ?_ rfl
    funext i; fin_cases i <;> rfl

end Remark

/-- **Remark 8.2.** The Jacobian of the graph `graphT` is `(ℤ/2)^4 × ℤ/40`. -/
theorem graphT_jac : Nonempty (Jac graphT ≃+ (Fin 4 → ZMod 2) × ZMod 40) :=
  Remark.graphT_jac'.map fun e => e.trans Remark.grpT

/-- The Jacobian of `graphT` is not annihilated by `8`. -/
theorem graphT_not_killed8 : ¬ Killed8 graphT := by
  intro h
  obtain ⟨e⟩ := graphT_jac
  have h8 := h (e.symm (0, 1))
  rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff] at h8
  exact absurd h8 (by decide)

end Jac8
