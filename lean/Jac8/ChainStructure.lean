/-
  Proposition 6.2 (combinatorial part): a connected graph in which every vertex of degree four
  has the local structure of Lemma 6.1 is a chain.
-/
import Jac8.Defs

open Classical

namespace Jac8

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-! ### Basic facts about neighbourhoods and side types -/

theorem adj_of_nbrs {x : V} {S : Finset V} (h : nbrs G x = S) (z : V) : G.Adj x z ↔ z ∈ S := by
  rw [← h, mem_nbrs]

theorem dg_eq_four {x a b c d : V} (h : nbrs G x = {a, b, c, d}) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : dg G x = 4 := by
  rw [dg, h, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd]
  · simp [hbc, hbd]
  · simp [hab, hac, had]

theorem SideType.symm {w w' s s' : V} (h : SideType G w w' s s') : SideType G w w' s' s := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨y, y', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · exact Or.inr (Or.inr ⟨y, y', a1, a2, a3, a4, a5, a6, a7, a9, a8⟩)

/-- The body of `Local4 G w`: `w'` is the twin of `w`, and `{s, s'}`, `{t, t'}` are the sides. -/
structure Loc (G : SimpleGraph V) (w w' s s' t t' : V) : Prop where
  ne : w' ≠ w
  twin : nbrs G w' = nbrs G w
  uniq : ∀ w'', w'' ≠ w → nbrs G w'' = nbrs G w → w'' = w'
  hs : s ≠ s'
  ht : t ≠ t'
  hst : s ≠ t
  hst' : s ≠ t'
  hs't : s' ≠ t
  hs't' : s' ≠ t'
  nb : nbrs G w = {s, s', t, t'}
  ts : SideType G w w' s s'
  tt : SideType G w w' t t'
  sep : ∀ a ∈ ({s, s'} : Finset V), ∀ b ∈ ({t, t'} : Finset V),
    ∀ p : G.Walk a b, w ∈ p.support ∨ w' ∈ p.support

theorem loc_of_local4 {w : V} (h : Local4 G w) : ∃ w' s s' t t', Loc G w w' s s' t t' := by
  obtain ⟨w', s, s', t, t', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨w', s, s', t, t', ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩⟩

namespace Loc

variable {w w' s s' t t' : V}

theorem adj_w (h : Loc G w w' s s' t t') (z : V) :
    G.Adj w z ↔ z = s ∨ z = s' ∨ z = t ∨ z = t' := by
  rw [adj_of_nbrs h.nb]; simp

theorem adj_w' (h : Loc G w w' s s' t t') (z : V) :
    G.Adj w' z ↔ z = s ∨ z = s' ∨ z = t ∨ z = t' := by
  rw [adj_of_nbrs (h.twin.trans h.nb)]; simp

theorem ne_of_mem (h : Loc G w w' s s' t t') {z : V} (hz : z = s ∨ z = s' ∨ z = t ∨ z = t') :
    z ≠ w ∧ z ≠ w' :=
  ⟨(G.ne_of_adj ((h.adj_w z).2 hz)).symm, (G.ne_of_adj ((h.adj_w' z).2 hz)).symm⟩

theorem flip (h : Loc G w w' s s' t t') : Loc G w w' s' s t t' where
  ne := h.ne
  twin := h.twin
  uniq := h.uniq
  hs := h.hs.symm
  ht := h.ht
  hst := h.hs't
  hst' := h.hs't'
  hs't := h.hst
  hs't' := h.hst'
  nb := by rw [h.nb, Finset.insert_comm]
  ts := h.ts.symm
  tt := h.tt
  sep := fun a ha b hb p => h.sep a (by rw [Finset.pair_comm]; exact ha) b hb p

theorem swap (h : Loc G w w' s s' t t') : Loc G w w' t t' s s' where
  ne := h.ne
  twin := h.twin
  uniq := h.uniq
  hs := h.ht
  ht := h.hs
  hst := h.hst.symm
  hst' := h.hs't.symm
  hs't := h.hst'.symm
  hs't' := h.hs't'.symm
  nb := by
    rw [h.nb]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  ts := h.tt
  tt := h.ts
  sep := fun a ha b hb p => by
    have := h.sep b hb a ha p.reverse
    simpa [SimpleGraph.Walk.support_reverse] using this

/-- If `{w, m}` is a side of the centre `{s, s'}`, where `s` is a neighbour of the vertex `w`
of degree four, then `m` is the twin of `w`. -/
theorem mate (h : Loc G w w' s s' t t') {m : V} (hT : SideType G s s' w m) (hm : m ≠ w) :
    m = w' := by
  rcases hT with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨z, z', -, -, -, -, -, -, -, h1, h2⟩
  · have ht : G.Adj w t := (h.adj_w t).2 (by simp)
    rw [adj_of_nbrs h1] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with e | e
    · exact absurd e.symm h.hst
    · exact absurd e.symm h.hs't
  · have ht : G.Adj w t := (h.adj_w t).2 (by simp)
    have ht' : G.Adj w t' := (h.adj_w t').2 (by simp)
    rw [adj_of_nbrs h1] at ht ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht ht'
    have e1 : t = m := by
      rcases ht with e | e | e
      · exact absurd e.symm h.hst
      · exact absurd e.symm h.hs't
      · exact e
    have e2 : t' = m := by
      rcases ht' with e | e | e
      · exact absurd e.symm h.hst'
      · exact absurd e.symm h.hs't'
      · exact e
    exact absurd (e1.trans e2.symm) h.ht
  · exact h.uniq m hm (h2.trans h1.symm)

/-- The descent step: a side of type (γ) is a centre whose sides are the old centre and the
pair `{y, y'}`. -/
theorem descend (hloc : ∀ w, dg G w = 4 → Local4 G w) (h : Loc G w w' s s' t t') {y y' : V}
    (hy : y ≠ y') (hyw : y ≠ w) (hyw' : y ≠ w') (hy'w : y' ≠ w) (hy'w' : y' ≠ w')
    (hs : nbrs G s = {w, w', y, y'}) (hs' : nbrs G s' = {w, w', y, y'}) :
    Loc G s s' y y' w w' := by
  have hdg : dg G s = 4 := dg_eq_four hs h.ne.symm hyw.symm hy'w.symm hyw'.symm hy'w'.symm hy
  obtain ⟨s'', a, a', b, b', hL⟩ := loc_of_local4 (hloc s hdg)
  have e : s' = s'' := hL.uniq s' h.hs.symm (hs'.trans hs.symm)
  subst e
  have hw : w ∈ ({a, a', b, b'} : Finset V) := by rw [← hL.nb, hs]; simp
  obtain ⟨m, u, u', hL'⟩ : ∃ m u u', Loc G s s' w m u u' := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with e | e | e | e
    · subst e; exact ⟨_, _, _, hL⟩
    · subst e; exact ⟨_, _, _, hL.flip⟩
    · subst e; exact ⟨_, _, _, hL.swap⟩
    · subst e; exact ⟨_, _, _, hL.swap.flip⟩
  have hm : m = w' := h.mate hL'.ts hL'.hs.symm
  subst hm
  have hu : u ∈ ({w, m, y, y'} : Finset V) := by rw [← hs, hL'.nb]; simp
  have hu' : u' ∈ ({w, m, y, y'} : Finset V) := by rw [← hs, hL'.nb]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hu'
  have hu1 : u = y ∨ u = y' := by
    rcases hu with e | e | e | e
    · exact absurd e.symm hL'.hst
    · exact absurd e.symm hL'.hs't
    · exact Or.inl e
    · exact Or.inr e
  have hu2 : u' = y ∨ u' = y' := by
    rcases hu' with e | e | e | e
    · exact absurd e.symm hL'.hst'
    · exact absurd e.symm hL'.hs't'
    · exact Or.inl e
    · exact Or.inr e
  rcases hu1 with e1 | e1 <;> rcases hu2 with e2 | e2
  · exact absurd (e1.trans e2.symm) hL'.ht
  · subst e1; subst e2; exact hL'.swap
  · subst e1; subst e2; exact hL'.swap.flip
  · exact absurd (e1.trans e2.symm) hL'.ht

end Loc

/-! ### Vertices reachable from a side avoiding the centre -/

/-- `z` can be reached from the side `{s, s'}` by a walk avoiding the centre `{w, w'}`. -/
def Av (G : SimpleGraph V) (w w' s s' z : V) : Prop :=
  ∃ a, (a = s ∨ a = s') ∧ ∃ p : G.Walk a z, w ∉ p.support ∧ w' ∉ p.support

omit [Fintype V] in
theorem Av.ne {w w' s s' z : V} (h : Av G w w' s s' z) : z ≠ w ∧ z ≠ w' := by
  obtain ⟨a, -, p, h1, h2⟩ := h
  constructor
  · rintro rfl; exact h1 p.end_mem_support
  · rintro rfl; exact h2 p.end_mem_support

omit [Fintype V] in
theorem Av.of_mem {w w' s s' z : V} (hz : z = s ∨ z = s') (h1 : z ≠ w) (h2 : z ≠ w') :
    Av G w w' s s' z :=
  ⟨z, hz, SimpleGraph.Walk.nil, by simpa using h1.symm, by simpa using h2.symm⟩

namespace Loc

variable {w w' s s' t t' : V}

theorem av_not (h : Loc G w w' s s' t t') {z : V} (hz : Av G w w' s s' z) : z ≠ t ∧ z ≠ t' := by
  obtain ⟨a, ha, p, h1, h2⟩ := hz
  constructor
  · rintro rfl
    rcases h.sep a (by simpa using ha) z (by simp) p with h3 | h3
    exacts [h1 h3, h2 h3]
  · rintro rfl
    rcases h.sep a (by simpa using ha) z (by simp) p with h3 | h3
    exacts [h1 h3, h2 h3]

/-- `K' ⊆ K` in the proof of the Claim. -/
theorem av_mono (h : Loc G w w' s s' t t') {y y' : V} (h' : Loc G s s' y y' w w') {z : V}
    (hz : Av G s s' y y' z) : Av G w w' s s' z := by
  obtain ⟨a, ha, p, h1, h2⟩ := hz
  have hsa : G.Adj s a := (h'.adj_w a).2 (by tauto)
  have key : ∀ x, (x = w ∨ x = w') → x ∉ p.support := by
    intro x hx hxp
    rcases h'.sep a (by simpa using ha) x (by simpa using hx) (p.takeUntil x hxp) with h3 | h3
    · exact h1 (p.support_takeUntil_subset_support hxp h3)
    · exact h2 (p.support_takeUntil_subset_support hxp h3)
  have hsw := h.ne_of_mem (z := s) (Or.inl rfl)
  refine ⟨s, Or.inl rfl, SimpleGraph.Walk.cons hsa p, ?_, ?_⟩
  · simp [SimpleGraph.Walk.support_cons, key w (Or.inl rfl), hsw.1.symm]
  · simp [SimpleGraph.Walk.support_cons, key w' (Or.inr rfl), hsw.2.symm]

end Loc

/-! ### Layers -/

/-- A layer, as a function on `Bool`. -/
def pr {V : Type*} (a b : V) : Bool → V := fun c => bif c then b else a

@[simp] theorem pr_false {V : Type*} (a b : V) : pr a b false = a := rfl
@[simp] theorem pr_true {V : Type*} (a b : V) : pr a b true = b := rfl

theorem pr_inj {V : Type*} {a b : V} (hab : a ≠ b) {c c' : Bool} (e : pr a b c = pr a b c') :
    c = c' := by
  cases c <;> cases c' <;> first | rfl | exact absurd e hab | exact absurd e.symm hab

/-- Prepend a layer to a sequence of layers. -/
def consL {V : Type*} (p : Bool → V) (L : ℕ → Bool → V) : ℕ → Bool → V
  | 0 => p
  | i + 1 => L i

@[simp] theorem consL_zero {V : Type*} (p : Bool → V) (L : ℕ → Bool → V) : consL p L 0 = p := rfl
@[simp] theorem consL_one {V : Type*} (p : Bool → V) (L : ℕ → Bool → V) : consL p L 1 = L 0 := rfl
@[simp] theorem consL_succ {V : Type*} (p : Bool → V) (L : ℕ → Bool → V) (i : ℕ) :
    consL p L (i + 1) = L i := rfl

theorem consL_inj {V : Type*} {a b : V} (hab : a ≠ b) {L : ℕ → Bool → V} {k : ℕ}
    (hne : ∀ i, i ≤ k → ∀ c, L i c ≠ a ∧ L i c ≠ b)
    (hinj : ∀ i j, i ≤ k → j ≤ k → ∀ c c', L i c = L j c' → i = j ∧ c = c') :
    ∀ i j, i ≤ k + 1 → j ≤ k + 1 → ∀ c c',
      consL (pr a b) L i c = consL (pr a b) L j c' → i = j ∧ c = c' := by
  intro i j hi hj c c' e
  cases i with
  | zero =>
    cases j with
    | zero => exact ⟨rfl, pr_inj hab e⟩
    | succ j =>
      exfalso
      have := hne j (by omega) c'
      cases c
      · exact this.1 e.symm
      · exact this.2 e.symm
  | succ i =>
    cases j with
    | zero =>
      exfalso
      have := hne i (by omega) c
      cases c'
      · exact this.1 e
      · exact this.2 e
    | succ j =>
      obtain ⟨h1, h2⟩ := hinj i j (by omega) (by omega) c c' e
      exact ⟨by omega, h2⟩

/-! ### The Claim -/

/-- The Claim in the proof of Proposition 6.2, by induction on the number of vertices reachable
from the side avoiding the centre. The layers are `L 0 = {w, w'}`, `L 1 = {s, s'}`, …,
`L (k + 1)`. -/
theorem claim (hloc : ∀ w, dg G w = 4 → Local4 G w) : ∀ n : ℕ, ∀ w w' s s' t t' : V,
    Loc G w w' s s' t t' → (Finset.univ.filter (Av G w w' s s')).card ≤ n →
    ∃ (k : ℕ) (L : ℕ → Bool → V) (b : Bool),
      L 0 = pr w w' ∧ L 1 = pr s s' ∧
      (∀ i j, i ≤ k + 1 → j ≤ k + 1 → ∀ c c', L i c = L j c' → i = j ∧ c = c') ∧
      (∀ i, i ≤ k → ∀ c, Av G w w' s s' (L (i + 1) c)) ∧
      (∀ i, i ≤ k → ∀ c z, G.Adj (L (i + 1) c) z ↔
        (∃ c', z = L i c') ∨ (i < k ∧ ∃ c', z = L (i + 2) c') ∨
          (i = k ∧ b = true ∧ z = L (i + 1) (!c))) ∧
      ∃ o o', Loc G (L k false) (L k true) (L (k + 1) false) (L (k + 1) true) o o' := by
  intro n
  induction n with
  | zero =>
    intro w w' s s' t t' h hc
    exfalso
    have hs := h.ne_of_mem (z := s) (Or.inl rfl)
    have hmem : s ∈ Finset.univ.filter (Av G w w' s s') := by
      simp [Av.of_mem (G := G) (s' := s') (Or.inl rfl) hs.1 hs.2]
    have := Finset.card_pos.2 ⟨s, hmem⟩
    omega
  | succ n ih =>
    intro w w' s s' t t' h hc
    have hsw := h.ne_of_mem (z := s) (Or.inl rfl)
    have hs'w := h.ne_of_mem (z := s') (Or.inr (Or.inl rfl))
    have hbase : ∀ c, Av G w w' s s' (pr s s' c) := by
      intro c
      cases c
      · exact Av.of_mem (Or.inl rfl) hsw.1 hsw.2
      · exact Av.of_mem (Or.inr rfl) hs'w.1 hs'w.2
    rcases h.ts with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨y, y', hy, hyw, hyw', hy'w, hy'w', -, -, h1, h2⟩
    · -- type (α)
      refine ⟨0, consL (pr w w') (fun _ => pr s s'), false, rfl, rfl, ?_, ?_, ?_, ⟨t, t', h⟩⟩
      · exact consL_inj h.ne.symm (fun i _ c => (hbase c).ne)
          (fun i j hi hj c c' e => ⟨by omega, pr_inj h.hs e⟩)
      · intro i _ c; exact hbase c
      · intro i hi c z
        obtain rfl : i = 0 := by omega
        show G.Adj (pr s s' c) z ↔ (∃ c', z = pr w w' c') ∨
          (0 < 0 ∧ ∃ c', z = pr s s' c') ∨ (0 = 0 ∧ false = true ∧ z = pr s s' (!c))
        cases c
        · simp [adj_of_nbrs h1]
        · simp [adj_of_nbrs h2]
    · -- type (β)
      refine ⟨0, consL (pr w w') (fun _ => pr s s'), true, rfl, rfl, ?_, ?_, ?_, ⟨t, t', h⟩⟩
      · exact consL_inj h.ne.symm (fun i _ c => (hbase c).ne)
          (fun i j hi hj c c' e => ⟨by omega, pr_inj h.hs e⟩)
      · intro i _ c; exact hbase c
      · intro i hi c z
        obtain rfl : i = 0 := by omega
        show G.Adj (pr s s' c) z ↔ (∃ c', z = pr w w' c') ∨
          (0 < 0 ∧ ∃ c', z = pr s s' c') ∨ (0 = 0 ∧ true = true ∧ z = pr s s' (!c))
        cases c
        · simp [adj_of_nbrs h1, or_assoc]
        · simp [adj_of_nbrs h2, or_assoc]
    · -- type (γ)
      have hd : Loc G s s' y y' w w' := h.descend hloc hy hyw hyw' hy'w hy'w' h1 h2
      have hlt : (Finset.univ.filter (Av G s s' y y')).card
          < (Finset.univ.filter (Av G w w' s s')).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hbase false⟩, fun hmem => ?_⟩
          exact (Finset.mem_filter.1 hmem).2.ne.1 rfl
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact h.av_mono hd hz
      obtain ⟨k, L, b, h0, hL1, hinj, hav, hadj, hend⟩ := ih s s' y y' w w' hd (by omega)
      have hav' : ∀ i, i ≤ k + 1 → ∀ c, Av G w w' s s' (L i c) := by
        intro i hi c
        cases i with
        | zero => rw [h0]; exact hbase c
        | succ i => exact h.av_mono hd (hav i (by omega) c)
      refine ⟨k + 1, consL (pr w w') L, b, rfl, h0, ?_, ?_, ?_, hend⟩
      · exact consL_inj h.ne.symm (fun i hi c => (hav' i hi c).ne) hinj
      · intro i hi c; exact hav' i hi c
      · intro i hi c z
        cases i with
        | zero =>
          show G.Adj (L 0 c) z ↔ (∃ c', z = pr w w' c') ∨
            (0 < k + 1 ∧ ∃ c', z = L 1 c') ∨ (0 = k + 1 ∧ b = true ∧ z = L 0 (!c))
          rw [h0, hL1]
          cases c
          · simp [adj_of_nbrs h1, or_assoc]
          · simp [adj_of_nbrs h2, or_assoc]
        | succ i =>
          show G.Adj (L (i + 1) c) z ↔ (∃ c', z = L i c') ∨
            (i + 1 < k + 1 ∧ ∃ c', z = L (i + 2) c') ∨
              (i + 1 = k + 1 ∧ b = true ∧ z = L (i + 1) (!c))
          rw [hadj i (by omega) c z]
          simp

/-! ### Certificates -/

/-- `{e, e'}` is a side of type (α) (`b = false`) or (β) (`b = true`) of the centre
`{c, c'}`. -/
def EndAt (G : SimpleGraph V) (c c' e e' : V) (b : Bool) : Prop :=
  (∃ o o', Loc G c c' e e' o o') ∧
  ∀ z, (G.Adj e z ↔ z = c ∨ z = c' ∨ (b = true ∧ z = e')) ∧
       (G.Adj e' z ↔ z = c ∨ z = c' ∨ (b = true ∧ z = e))

/-- A description of `G` as a chain with layers `M 0, …, M (m - 1)`; `b0` and `b1` say
whether the first and the last layer carry an edge. -/
structure Cert (G : SimpleGraph V) (m : ℕ) (b0 b1 : Bool) (M : ℕ → Bool → V) : Prop where
  inj : ∀ i j, i < m → j < m → ∀ c c', M i c = M j c' → i = j ∧ c = c'
  adj : ∀ i, i < m → ∀ c z, G.Adj (M i c) z ↔
    (1 ≤ i ∧ ∃ c', z = M (i - 1) c') ∨ (i + 1 < m ∧ ∃ c', z = M (i + 1) c') ∨
      (z = M i (!c) ∧ ((i = 0 ∧ b0 = true) ∨ (i + 1 = m ∧ b1 = true)))

theorem endAt_of_claim {k : ℕ} {L : ℕ → Bool → V} {b : Bool}
    (hadj : ∀ i, i ≤ k → ∀ c z, G.Adj (L (i + 1) c) z ↔
        (∃ c', z = L i c') ∨ (i < k ∧ ∃ c', z = L (i + 2) c') ∨
          (i = k ∧ b = true ∧ z = L (i + 1) (!c)))
    (hend : ∃ o o', Loc G (L k false) (L k true) (L (k + 1) false) (L (k + 1) true) o o') :
    EndAt G (L k false) (L k true) (L (k + 1) false) (L (k + 1) true) b := by
  refine ⟨hend, fun z => ⟨?_, ?_⟩⟩
  · rw [hadj k le_rfl false z]; simp [or_assoc]
  · rw [hadj k le_rfl true z]; simp [or_assoc]

/-- Every centre leads to an end of the chain. -/
theorem exists_endAt (hloc : ∀ w, dg G w = 4 → Local4 G w) {w w' s s' t t' : V}
    (h : Loc G w w' s s' t t') : ∃ c c' e e' b, EndAt G c c' e e' b := by
  obtain ⟨k, L, b, -, -, -, -, hadj, hend⟩ := claim hloc _ w w' s s' t t' h le_rfl
  exact ⟨_, _, _, _, _, endAt_of_claim hadj hend⟩

/-- Starting from an end of the chain, the Claim describes the whole graph. -/
theorem cert_of_endAt (hloc : ∀ w, dg G w = 4 → Local4 G w) {c c' e e' : V} {b0 : Bool}
    (hE : EndAt G c c' e e' b0) :
    ∃ (m : ℕ) (b1 : Bool) (M : ℕ → Bool → V), 3 ≤ m ∧ Cert G m b0 b1 M ∧
      ∃ c2 c2' e2 e2', EndAt G c2 c2' e2 e2' b1 := by
  obtain ⟨⟨o, o', hL⟩, hEadj⟩ := hE
  obtain ⟨k, L, b, h0, h1, hinj, hav, hadj, hend⟩ := claim hloc _ c c' o o' e e' hL.swap le_rfl
  have hne : ∀ i, i ≤ k + 1 → ∀ x, L i x ≠ e ∧ L i x ≠ e' := by
    intro i hi x
    cases i with
    | zero =>
      rw [h0]
      have he := hL.ne_of_mem (z := e) (Or.inl rfl)
      have he' := hL.ne_of_mem (z := e') (Or.inr (Or.inl rfl))
      cases x
      · exact ⟨he.1.symm, he'.1.symm⟩
      · exact ⟨he.2.symm, he'.2.symm⟩
    | succ i => exact hL.swap.av_not (hav i (by omega) x)
  refine ⟨k + 3, b, consL (pr e e') L, by omega, ⟨?_, ?_⟩, _, _, _, _, endAt_of_claim hadj hend⟩
  · intro i j hi hj
    exact consL_inj hL.hs hne hinj i j (by omega) (by omega)
  · intro i hi x z
    match i, hi with
    | 0, _ =>
      show G.Adj (pr e e' x) z ↔ (1 ≤ 0 ∧ ∃ c', z = consL (pr e e') L (0 - 1) c') ∨
        (0 + 1 < k + 3 ∧ ∃ c', z = L 0 c') ∨
          (z = pr e e' (!x) ∧ ((0 = 0 ∧ b0 = true) ∨ (0 + 1 = k + 3 ∧ b = true)))
      rw [h0]
      have e1 : ¬ (0 + 1 = k + 3) := by omega
      cases x
      · simp only [pr_false, (hEadj z).1, Bool.exists_bool, pr_true, Bool.not_false, e1]
        simp; tauto
      · simp only [pr_false, (hEadj z).2, Bool.exists_bool, pr_true, Bool.not_true, e1]
        simp; tauto
    | 1, _ =>
      show G.Adj (L 0 x) z ↔ (1 ≤ 1 ∧ ∃ c', z = pr e e' c') ∨
        (1 + 1 < k + 3 ∧ ∃ c', z = L 1 c') ∨
          (z = L 0 (!x) ∧ ((1 = 0 ∧ b0 = true) ∨ (1 + 1 = k + 3 ∧ b = true)))
      rw [h0, h1]
      have e1 : ¬ (1 + 1 = k + 3) := by omega
      have e2 : 1 + 1 < k + 3 := by omega
      cases x
      · simp only [pr_false, hL.adj_w z, Bool.exists_bool, pr_true, e1, e2]
        simp; tauto
      · simp only [pr_false, hL.adj_w' z, Bool.exists_bool, pr_true, e1, e2]
        simp; tauto
    | i + 2, hi =>
      show G.Adj (L (i + 1) x) z ↔ (1 ≤ i + 2 ∧ ∃ c', z = L i c') ∨
        (i + 2 + 1 < k + 3 ∧ ∃ c', z = L (i + 2) c') ∨
          (z = L (i + 1) (!x) ∧ ((i + 2 = 0 ∧ b0 = true) ∨ (i + 2 + 1 = k + 3 ∧ b = true)))
      rw [hadj i (by omega) x z]
      have e1 : (i + 2 + 1 < k + 3) ↔ i < k := by omega
      have e2 : (i + 2 + 1 = k + 3) ↔ i = k := by omega
      have e3 : 1 ≤ i + 2 := by omega
      have e4 : ¬ (i + 2 = 0) := by omega
      simp only [e1, e2, e3, e4, true_and, false_and, false_or]
      tauto

omit [Fintype V] in
/-- A certificate gives an isomorphism with a chain. -/
theorem Cert.iso (hconn : G.Connected) {m e : ℕ} {b0 b1 : Bool} {M : ℕ → Bool → V}
    (hC : Cert G m b0 b1 M) (hm : 1 ≤ m) (h1 : 1 ≤ e ↔ b0 = true) (h2 : 2 ≤ e ↔ b1 = true) :
    Nonempty (G ≃g chain m e) := by
  let φ : Fin m × Bool → V := fun p => M p.1 p.2
  have hinj : Function.Injective φ := by
    rintro ⟨i, c⟩ ⟨j, c'⟩ h
    obtain ⟨h3, h4⟩ := hC.inj i j i.2 j.2 c c' h
    exact Prod.ext (Fin.ext h3) h4
  have hclosed : ∀ u v, G.Adj u v → u ∈ Set.range φ → v ∈ Set.range φ := by
    rintro _ v huv ⟨⟨i, c⟩, rfl⟩
    rcases (hC.adj i i.2 c v).1 huv with ⟨h3, c', rfl⟩ | ⟨h3, c', rfl⟩ | ⟨rfl, -⟩
    · exact ⟨(⟨i - 1, by omega⟩, c'), rfl⟩
    · exact ⟨(⟨i + 1, h3⟩, c'), rfl⟩
    · exact ⟨(i, !c), rfl⟩
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨p⟩ := hconn.preconnected (φ (⟨0, hm⟩, false)) x
    have : ∀ u v (p : G.Walk u v), u ∈ Set.range φ → v ∈ Set.range φ := by
      intro u v p
      induction p with
      | nil => exact id
      | cons h p ih => exact fun hu => ih (hclosed _ _ h hu)
    exact this _ _ p ⟨_, rfl⟩
  let ψ : Fin m × Bool ≃ V := Equiv.ofBijective φ ⟨hinj, hsurj⟩
  refine ⟨SimpleGraph.Iso.symm ⟨ψ, ?_⟩⟩
  rintro ⟨i, c⟩ ⟨j, c'⟩
  show G.Adj (M i c) (M j c') ↔ (chain m e).Adj (i, c) (j, c')
  rw [hC.adj i i.2 c]
  show _ ↔ ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∨
    (i = j ∧ c ≠ c' ∧ (((i : ℕ) = 0 ∧ 1 ≤ e) ∨ ((i : ℕ) + 1 = m ∧ 2 ≤ e)))
  constructor
  · rintro (⟨h3, c'', h4⟩ | ⟨h3, c'', h4⟩ | ⟨h4, h5⟩)
    · have := (hC.inj j (i - 1) j.2 (by omega) c' c'' h4).1
      left; right; omega
    · have := (hC.inj j (i + 1) j.2 h3 c' c'' h4).1
      left; left; omega
    · obtain ⟨h6, h7⟩ := hC.inj j i j.2 i.2 c' (!c) h4
      right
      refine ⟨Fin.ext h6.symm, ?_, ?_⟩
      · rw [h7]; cases c <;> simp
      · rcases h5 with ⟨h8, h9⟩ | ⟨h8, h9⟩
        · exact Or.inl ⟨h8, h1.2 h9⟩
        · exact Or.inr ⟨h8, h2.2 h9⟩
  · rintro ((h3 | h3) | ⟨h3, h4, h5⟩)
    · right; left
      exact ⟨by omega, c', by rw [h3]⟩
    · left
      refine ⟨by omega, c', ?_⟩
      have : (i : ℕ) - 1 = j := by omega
      rw [this]
    · right; right
      subst h3
      have hc : c' = !c := by cases c <;> cases c' <;> simp_all
      refine ⟨by rw [hc], ?_⟩
      rcases h5 with ⟨h8, h9⟩ | ⟨h8, h9⟩
      · exact Or.inl ⟨h8, h1.1 h9⟩
      · exact Or.inr ⟨h8, h2.1 h9⟩

/-- Proposition 6.2 (combinatorial part). -/
theorem chain_of_local4 {V : Type*} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (hmax : ∀ x, dg G x ≤ 4) (h4 : ∃ x, dg G x = 4) (hloc : ∀ w, dg G w = 4 → Local4 G w) :
    ∃ m e : ℕ, 3 ≤ m ∧ e ≤ 2 ∧ Nonempty (G ≃g chain m e) := by
  have _ := hmax -- not needed: `Local4` already bounds the relevant degrees
  obtain ⟨x, hx⟩ := h4
  obtain ⟨w', s, s', t, t', hL⟩ := loc_of_local4 (hloc x hx)
  obtain ⟨c, c', e, e', b0, hE⟩ := exists_endAt hloc hL
  obtain ⟨m, b1, M, hm, hC, c2, c2', e2, e2', hE2⟩ := cert_of_endAt hloc hE
  by_cases hb : b0 = true ∨ b1 = false
  · refine ⟨m, b0.toNat + b1.toNat, hm, ?_, hC.iso hconn (by omega) ?_ ?_⟩
    · cases b0 <;> cases b1 <;> simp
    · cases b0 <;> cases b1 <;> simp at hb ⊢
    · cases b0 <;> cases b1 <;> simp at hb ⊢
  · have hb0 : b0 = false := by cases b0 <;> simp_all
    have hb1 : b1 = true := by cases b1 <;> simp_all
    subst hb1
    obtain ⟨m', b3, M', hm', hC', -⟩ := cert_of_endAt hloc hE2
    refine ⟨m', 1 + b3.toNat, hm', ?_, hC'.iso hconn (by omega) ?_ ?_⟩
    · cases b3 <;> simp
    · cases b3 <;> simp
    · cases b3 <;> simp

end Jac8

#print axioms Jac8.chain_of_local4
