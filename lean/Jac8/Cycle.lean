/-
  A `2`-connected graph of maximum degree at most two is a cycle.
-/
import Jac8.Defs

namespace Jac8

open SimpleGraph

variable {V : Type*} [Fintype V]

/-- A `2`-connected graph has a vertex different from two given ones. -/
private theorem cyc_third {G : SimpleGraph V} (h : TwoConn G) (x y : V) :
    ∃ v, v ≠ x ∧ v ≠ y := by
  classical
  by_contra hc
  have h1 : (Finset.univ : Finset V) ⊆ {x, y} := fun v _ => by
    by_cases hvx : v = x
    · simp [hvx]
    · by_cases hvy : v = y
      · simp [hvy]
      · exact absurd ⟨v, hvx, hvy⟩ hc
  have h2 := Finset.card_le_card h1
  have h3 := Finset.card_le_two (a := x) (b := y)
  rw [Finset.card_univ] at h2
  have := h.1
  omega

/-- A `2`-connected graph is connected. -/
private theorem cyc_conn {G : SimpleGraph V} (h : TwoConn G) (x y : V) : G.Reachable x y := by
  obtain ⟨v, hvx, hvy⟩ := cyc_third h x y
  obtain ⟨p, _⟩ := h.2 v x y hvx.symm hvy.symm
  exact ⟨p⟩

/-- In a `2`-connected graph every neighbour of `x` has a companion: a second neighbour. -/
private theorem cyc_other {G : SimpleGraph V} (h : TwoConn G) {x y : V} (hxy : G.Adj x y) :
    ∃ w, G.Adj x w ∧ w ≠ y := by
  obtain ⟨z, hzx, hzy⟩ := cyc_third h x y
  obtain ⟨p, hp⟩ := h.2 y x z (G.ne_of_adj hxy) hzy
  cases p with
  | nil => exact absurd rfl hzx
  | cons hadj q =>
    rename_i w
    refine ⟨w, hadj, ?_⟩
    rintro rfl
    exact hp (by simp)

/-- With maximum degree two, the graph consists of cycles in the sense of Mathlib. -/
private theorem cyc_isCycles {G : SimpleGraph V} (h : TwoConn G) (hmax : ∀ x, dg G x ≤ 2) :
    G.IsCycles := by
  classical
  rintro x ⟨y, hy⟩
  obtain ⟨w, hw, hwy⟩ := cyc_other h hy
  have hset : G.neighborSet x = ↑(nbrs G x) := by
    ext z
    simp
  rw [hset, Set.ncard_coe_finset]
  have h1 : ({y, w} : Finset V) ⊆ nbrs G x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_nbrs.mpr hy
    · exact mem_nbrs.mpr hw
  have h2 := Finset.card_le_card h1
  rw [Finset.card_pair hwy.symm] at h2
  have := hmax x
  unfold dg at this
  omega

/-- A vertex of degree at most two with two known distinct neighbours has no other neighbour. -/
private theorem cyc_nbr {G : SimpleGraph V} {x y w z : V} (hd : dg G x ≤ 2) (hy : G.Adj x y)
    (hw : G.Adj x w) (hyw : y ≠ w) (hz : G.Adj x z) : z = y ∨ z = w := by
  classical
  by_contra hc
  rw [not_or] at hc
  have h1 : ({z, y, w} : Finset V) ⊆ nbrs G x := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact mem_nbrs.mpr hz
    · exact mem_nbrs.mpr hy
    · exact mem_nbrs.mpr hw
  have h2 := Finset.card_le_card h1
  have h3 : ({z, y, w} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hc.1, hc.2]), Finset.card_pair hyw]
  unfold dg at hd
  omega

/-- Adjacency in the cycle graph in terms of the natural numbers underlying `Fin n`. -/
private theorem cyc_adj {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val + 1 = n) ∨ (v.val = 0 ∧ u.val + 1 = n) := by
  rw [cycleGraph_adj']
  have hu := u.isLt
  have hv := v.isLt
  rcases lt_trichotomy u v with h | h | h
  · have h1 := Fin.coe_sub_iff_lt.mpr h
    have h2 := Fin.coe_sub_iff_le.mpr h.le
    have h' : u.val < v.val := h
    omega
  · subst h
    have h1 := Fin.coe_sub_iff_le.mpr (le_refl u)
    omega
  · have h1 := Fin.coe_sub_iff_lt.mpr h
    have h2 := Fin.coe_sub_iff_le.mpr h.le
    have h' : v.val < u.val := h
    omega

theorem cycle_of_maxdeg_two {V : Type*} [Fintype V] (G : SimpleGraph V) (h2 : TwoConn G)
    (hmax : ∀ x, dg G x ≤ 2) : ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃g SimpleGraph.cycleGraph n) := by
  have hcyc := cyc_isCycles h2 hmax
  have hne : Nonempty V := by
    have := h2.1
    exact Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  obtain ⟨u, huv, -⟩ := cyc_third h2 v v
  have hnb : (G.neighborSet v).Nonempty := by
    obtain ⟨p⟩ := cyc_conn h2 v u
    cases p with
    | nil => exact absurd rfl huv
    | cons hadj q => exact ⟨_, hadj⟩
  obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk v) (by simp) hnb
  have hsupp : ∀ x, x ∈ p.support := by
    intro x
    rw [← Walk.mem_verts_toSubgraph, hverts, ConnectedComponent.mem_supp_iff,
      ConnectedComponent.eq]
    exact cyc_conn h2 x v
  have h3 := hp.three_le_length
  refine ⟨p.length, h3, ?_⟩
  have hinj : ∀ i j, i < p.length → j < p.length → p.getVert i = p.getVert j → i = j :=
    fun i j hi hj h => hp.getVert_injOn'
      (by simp only [Set.mem_ofPred_eq]; omega) (by simp only [Set.mem_ofPred_eq]; omega) h
  have hadj : ∀ i, i < p.length → G.Adj (p.getVert i) (p.getVert (i + 1)) :=
    fun i hi => p.adj_getVert_succ hi
  have hn0 : p.getVert p.length = p.getVert 0 := by
    rw [p.getVert_length, p.getVert_zero]
  have hsurj : ∀ x, ∃ i, i < p.length ∧ p.getVert i = x := by
    intro x
    obtain ⟨i, hi, hin⟩ := Walk.mem_support_iff_exists_getVert.mp (hsupp x)
    rcases Nat.lt_or_ge i p.length with h | h
    · exact ⟨i, h, hi⟩
    · have hil : i = p.length := le_antisymm hin h
      rw [hil, hn0] at hi
      exact ⟨0, by omega, hi⟩
  let f : Fin p.length → V := fun i => p.getVert i.val
  have hfb : Function.Bijective f :=
    ⟨fun i j h => Fin.ext (hinj _ _ i.isLt j.isLt h), fun x => by
      obtain ⟨i, hi, hx⟩ := hsurj x
      exact ⟨⟨i, hi⟩, hx⟩⟩
  have key : ∀ i j : Fin p.length, G.Adj (f i) (f j) ↔ (cycleGraph p.length).Adj i j := by
    intro i j
    rw [cyc_adj h3]
    have hi := i.isLt
    have hj := j.isLt
    constructor
    · intro hij
      have hs : ∃ s, s < p.length ∧ G.Adj (p.getVert i.val) (p.getVert s) ∧
          (s = i.val + 1 ∨ (s = 0 ∧ i.val + 1 = p.length)) := by
        by_cases hc : i.val + 1 = p.length
        · refine ⟨0, by omega, ?_, Or.inr ⟨rfl, hc⟩⟩
          have := hadj i.val hi
          rwa [hc, hn0] at this
        · exact ⟨i.val + 1, by omega, hadj i.val hi, Or.inl rfl⟩
      have hr : ∃ r, r < p.length ∧ G.Adj (p.getVert i.val) (p.getVert r) ∧
          (r + 1 = i.val ∨ (i.val = 0 ∧ r + 1 = p.length)) := by
        by_cases hc : i.val = 0
        · refine ⟨p.length - 1, by omega, ?_, Or.inr ⟨hc, by omega⟩⟩
          have := hadj (p.length - 1) (by omega)
          have e : p.length - 1 + 1 = p.length := by omega
          rw [e, hn0, ← hc] at this
          exact this.symm
        · refine ⟨i.val - 1, by omega, ?_, Or.inl (by omega)⟩
          have := hadj (i.val - 1) (by omega)
          have e : i.val - 1 + 1 = i.val := by omega
          rw [e] at this
          exact this.symm
      obtain ⟨s, hsl, hsadj, hs⟩ := hs
      obtain ⟨r, hrl, hradj, hr⟩ := hr
      have hsr : p.getVert s ≠ p.getVert r := by
        intro h
        have := hinj s r hsl hrl h
        omega
      rcases cyc_nbr (hmax _) hsadj hradj hsr hij with h | h
      · have := hinj j.val s hj hsl h
        omega
      · have := hinj j.val r hj hrl h
        omega
    · rintro (h | h | ⟨h0, h1⟩ | ⟨h0, h1⟩)
      · have := hadj i.val hi
        rw [h] at this
        exact this
      · have := hadj j.val hj
        rw [h] at this
        exact this.symm
      · have := hadj j.val hj
        rw [h1, hn0, ← h0] at this
        exact this.symm
      · have := hadj i.val hi
        rw [h1, hn0, ← h0] at this
        exact this
  exact ⟨(({ toEquiv := Equiv.ofBijective f hfb, map_rel_iff' := fun {a b} => key a b } :
    cycleGraph p.length ≃g G)).symm⟩

end Jac8

#print axioms Jac8.cycle_of_maxdeg_two
