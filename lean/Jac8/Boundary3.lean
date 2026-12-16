/-
  Section 5, part 3: the exceptional `3 × 3` matrices, Lemma 5.3 (b)–(d).
-/
import Jac8.Boundary2

open Classical
open Finset

namespace Jac8

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- A graph on four vertices `x0, y0, x1, y1` in which the two layers `{x0, y0}`, `{x1, y1}`
are completely joined is a chain `Γ_2^e`. -/
theorem iso_chain2 (G : SimpleGraph V) (e : ℕ) (x0 y0 x1 y1 : V)
    (d1 : x0 ≠ y0) (d2 : x0 ≠ x1) (d3 : x0 ≠ y1) (d4 : y0 ≠ x1) (d5 : y0 ≠ y1) (d6 : x1 ≠ y1)
    (hall : ∀ z, z = x0 ∨ z = y0 ∨ z = x1 ∨ z = y1)
    (c1 : G.Adj x0 x1) (c2 : G.Adj x0 y1) (c3 : G.Adj y0 x1) (c4 : G.Adj y0 y1)
    (h0 : G.Adj x0 y0 ↔ 1 ≤ e) (h1 : G.Adj x1 y1 ↔ 2 ≤ e) : Nonempty (G ≃g chain 2 e) := by
  let φ : Fin 2 × Bool → V := fun a =>
    if a.1 = 0 then (if a.2 then y0 else x0) else (if a.2 then y1 else x1)
  have hinj : Function.Injective φ := by
    have d1' := d1.symm
    have d2' := d2.symm
    have d3' := d3.symm
    have d4' := d4.symm
    have d5' := d5.symm
    have d6' := d6.symm
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    fin_cases a <;> fin_cases c <;> cases b <;> cases d <;> simp_all [φ]
  have hsurj : Function.Surjective φ := by
    intro z
    rcases hall z with rfl | rfl | rfl | rfl
    · exact ⟨(0, false), by simp [φ]⟩
    · exact ⟨(0, true), by simp [φ]⟩
    · exact ⟨(1, false), by simp [φ]⟩
    · exact ⟨(1, true), by simp [φ]⟩
  have c1' := c1.symm
  have c2' := c2.symm
  have c3' := c3.symm
  have c4' := c4.symm
  have h0' : G.Adj y0 x0 ↔ 1 ≤ e := by rw [G.adj_comm]; exact h0
  have h1' : G.Adj y1 x1 ↔ 2 ≤ e := by rw [G.adj_comm]; exact h1
  have hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ (chain 2 e).Adj a b := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases c <;> cases b <;> cases d <;>
      simp [φ, chain, c1, c2, c3, c4, c1', c2', c3', c4', h0, h1, h0', h1']
  exact ⟨({ toEquiv := Equiv.ofBijective φ ⟨hinj, hsurj⟩
            map_rel_iff' := fun {a b} => hadj a b } : chain 2 e ≃g G).symm⟩

namespace Setup

variable (S : Setup V)

theorem mem_cases (z : V) : z = S.v ∨ z ∈ S.N ∨ z ∈ S.U := by
  by_cases h1 : z = S.v
  · exact Or.inl h1
  by_cases h2 : S.B.Adj S.v z
  · exact Or.inr (Or.inl (S.mem_N.2 h2))
  · exact Or.inr (Or.inr (S.mem_U.2 ⟨h1, h2⟩))

/-- Row `i₁` of the linear equations when `N = {i₁, i₂, i₃}`. -/
theorem lin3 (hH : S.HarmFacts) {i₁ i₂ i₃ : V} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hN : S.N = {i₁, i₂, i₃}) {j : V} (hj : j ∈ S.N) :
    (S.M i₁ j : ℚ) + S.c i₁ i₂ * ((S.M i₁ j : ℚ) - S.M i₂ j)
      + S.c i₁ i₃ * ((S.M i₁ j : ℚ) - S.M i₃ j) = if i₁ = j then 8 else 0 := by
  have m1 : i₁ ∈ S.N := by rw [hN]; simp
  have he : S.N.erase i₁ = {i₂, i₃} := by
    rw [hN, Finset.erase_insert (by simp [h12, h13])]
  have := S.lin_eq hH m1 hj
  rw [he, Finset.sum_pair h23] at this
  linarith

theorem c_sum3 {i₁ i₂ i₃ : V} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hN : S.N = {i₁, i₂, i₃}) : ∑ l ∈ S.N.erase i₁, S.c i₁ l = S.c i₁ i₂ + S.c i₁ i₃ := by
  have he : S.N.erase i₁ = {i₂, i₃} := by
    rw [hN, Finset.erase_insert (by simp [h12, h13])]
  rw [he, Finset.sum_pair h23]

omit [Fintype V] in
theorem perm132 {s : Finset V} {i₁ i₂ i₃ : V} (hN : s = {i₁, i₂, i₃}) : s = {i₁, i₃, i₂} := by
  rw [hN]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

omit [Fintype V] in
theorem perm213 {s : Finset V} {i₁ i₂ i₃ : V} (hN : s = {i₁, i₂, i₃}) : s = {i₂, i₁, i₃} := by
  rw [hN]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

omit [Fintype V] in
theorem perm312 {s : Finset V} {i₁ i₂ i₃ : V} (hN : s = {i₁, i₂, i₃}) : s = {i₃, i₁, i₂} := by
  rw [hN]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- The diagonal of `M` when `N = {i₁, i₂, i₃}`. -/
theorem diag3 (hP : S.PotFacts) {i₁ i₂ i₃ : V} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hN : S.N = {i₁, i₂, i₃}) : S.M i₁ i₁ = 8 - S.M i₁ i₂ - S.M i₁ i₃ := by
  have m1 : i₁ ∈ S.N := by rw [hN]; simp
  have r1 := S.M_rowsum hP m1
  rw [hN, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at r1
  linarith

/-- Lemma 5.3 (b). -/
theorem lem53b (hP : S.PotFacts) (hH : S.HarmFacts) (h3 : S.d = 3) : ¬ S.Shape 3 1 1 := by
  rintro ⟨i₁, i₂, i₃, h12, h13, h23, hN, a, b, c⟩
  have m1 : i₁ ∈ S.N := by rw [hN]; simp
  have m2 : i₂ ∈ S.N := by rw [hN]; simp
  have m3 : i₃ ∈ S.N := by rw [hN]; simp
  have s21 := S.M_symm hP i₂ i₁
  have s32 := S.M_symm hP i₃ i₂
  have d2 := S.diag3 hP h12.symm h23 h13 (perm213 hN)
  rw [s21, a, c] at d2
  have e := S.lin3 hH h12 h13 h23 hN m2
  rw [ite_eq_right h12, a, d2, s32, c] at e
  have hs := S.c_sum_le hH m1
  rw [S.c_sum3 h12 h13 h23 hN] at hs
  have hd : (S.d : ℚ) = 3 := by exact_mod_cast h3
  rw [hd] at hs
  have h0 := S.c_nonneg hH i₁ m3
  push_cast at e
  linarith

/-- Lemma 5.3 (c). -/
theorem lem53c (hP : S.PotFacts) (hH : S.HarmFacts) (h3 : S.d = 3)
    (h : S.Shape 1 2 2) : Nonempty (S.B ≃g chain 2 1) := by
  obtain ⟨i₁, i₂, i₃, h12, h13, h23, hN, a, b, c⟩ := h
  have m1 : i₁ ∈ S.N := by rw [hN]; simp
  have m2 : i₂ ∈ S.N := by rw [hN]; simp
  have m3 : i₃ ∈ S.N := by rw [hN]; simp
  have s21 := S.M_symm hP i₂ i₁
  have s31 := S.M_symm hP i₃ i₁
  have s32 := S.M_symm hP i₃ i₂
  have hd : (S.d : ℚ) = 3 := by exact_mod_cast h3
  have d2 := S.diag3 hP h12.symm h23 h13 (perm213 hN)
  rw [s21, a, c] at d2
  have d3 := S.diag3 hP h13.symm h23.symm h12 (perm312 hN)
  rw [s31, s32, b, c] at d3
  -- row 3 is tight
  have e3 := S.lin3 hH h13.symm h23.symm h12 (perm312 hN) m3
  rw [ite_eq_left rfl, d3, b, c] at e3
  push_cast at e3
  have hs3 := S.c_sum3 h13.symm h23.symm h12 (perm312 hN)
  have ht3 := S.c_tight hH m3 (by rw [hs3, hd]; linarith)
  have c31 := ht3.2 i₁
  have c32 := ht3.2 i₂
  have a31 : S.B.Adj i₃ i₁ := by
    by_contra hn
    rw [ite_eq_right hn] at c31
    split_ifs at c32 <;> linarith
  have a32 : S.B.Adj i₃ i₂ := by
    by_contra hn
    rw [ite_eq_right hn] at c32
    split_ifs at c31
    linarith
  -- row 1
  have e13 := S.lin3 hH h12 h13 h23 hN m3
  rw [ite_eq_right h13, b, c, d3] at e13
  have e12 := S.lin3 hH h12 h13 h23 hN m2
  rw [ite_eq_right h12, a, d2, s32, c] at e12
  push_cast at e13 e12
  have c12 : S.c i₁ i₂ = 0 := by linarith
  have n12 : ¬ S.B.Adj i₁ i₂ := S.not_adj_of_c_lt_one hH m2 (by rw [c12]; norm_num)
  -- the interior is empty
  have hU : ∀ x, x ∉ S.U := by
    intro x hx
    have hno3 : ¬ S.Touches x i₃ := by
      rintro ⟨y, hy, hadj⟩
      exact ht3.1 y (S.mem_U_of_reach hx hy) hadj.symm
    obtain ⟨p, hp, q, hq, hpq, tp, tq⟩ := hP.touches_two x hx
    have t1 : S.Touches x i₁ := by
      rw [hN] at hp hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl
      · exact tp
      · rcases hq with rfl | rfl | rfl
        · exact tq
        · exact absurd rfl hpq
        · exact absurd tq hno3
      · exact absurd tp hno3
    have t2 : S.Touches x i₂ := by
      rw [hN] at hp hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl
      · rcases hq with rfl | rfl | rfl
        · exact absurd rfl hpq
        · exact tq
        · exact absurd tq hno3
      · exact tp
      · exact absurd tp hno3
    obtain ⟨y, hy, hadj⟩ := t1
    have hyU := S.mem_U_of_reach hx hy
    have hpos := S.p_pos_of_touches hH hyU m2 (S.touches_of_reach hy t2)
    have := S.p_le_c hH m2 hyU hadj.symm
    linarith
  have hall : ∀ z, z = S.v ∨ z = i₃ ∨ z = i₁ ∨ z = i₂ := by
    intro z
    rcases S.mem_cases z with h | h | h
    · exact Or.inl h
    · rw [hN] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      tauto
    · exact absurd h (hU z)
  exact iso_chain2 S.B 1 S.v i₃ i₁ i₂ (S.ne_v_of_mem_N₁ m3).symm (S.ne_v_of_mem_N₁ m1).symm
    (S.ne_v_of_mem_N₁ m2).symm h13.symm h23.symm h12 hall (S.mem_N.1 m1) (S.mem_N.1 m2) a31 a32
    (by simpa using S.mem_N.1 m3) (by simpa using n12)

/-- Lemma 5.3 (d). -/
theorem lem53d (hP : S.PotFacts) (hH : S.HarmFacts) (h3 : S.d = 3)
    (h : S.Shape 2 2 2) : Nonempty (S.B ≃g chain 2 2) := by
  obtain ⟨i₁, i₂, i₃, h12, h13, h23, hN, a, b, c⟩ := h
  have m1 : i₁ ∈ S.N := by rw [hN]; simp
  have m2 : i₂ ∈ S.N := by rw [hN]; simp
  have m3 : i₃ ∈ S.N := by rw [hN]; simp
  have s21 := S.M_symm hP i₂ i₁
  have s31 := S.M_symm hP i₃ i₁
  have s32 := S.M_symm hP i₃ i₂
  have hd : (S.d : ℚ) = 3 := by exact_mod_cast h3
  have d1 := S.diag3 hP h12 h13 h23 hN
  rw [a, b] at d1
  have d2 := S.diag3 hP h12.symm h23 h13 (perm213 hN)
  rw [s21, a, c] at d2
  have d3 := S.diag3 hP h13.symm h23.symm h12 (perm312 hN)
  rw [s31, s32, b, c] at d3
  have e1 := S.lin3 hH h12 h13 h23 hN m1
  rw [ite_eq_left rfl, d1, s21, s31, a, b] at e1
  have e2 := S.lin3 hH h12.symm h23 h13 (perm213 hN) m2
  rw [ite_eq_left rfl, d2, a, s32, c] at e2
  have e3 := S.lin3 hH h13.symm h23.symm h12 (perm312 hN) m3
  rw [ite_eq_left rfl, d3, b, c] at e3
  push_cast at e1 e2 e3
  have ht1 := S.c_tight hH m1 (by rw [S.c_sum3 h12 h13 h23 hN, hd]; linarith)
  have ht2 := S.c_tight hH m2 (by rw [S.c_sum3 h12.symm h23 h13 (perm213 hN), hd]; linarith)
  have ht3 := S.c_tight hH m3 (by
    rw [S.c_sum3 h13.symm h23.symm h12 (perm312 hN), hd]; linarith)
  have c12 := ht1.2 i₂
  have c13 := ht1.2 i₃
  have c21 := ht2.2 i₁
  have c23 := ht2.2 i₃
  have a12 : S.B.Adj i₁ i₂ := by
    by_contra hn
    rw [ite_eq_right hn] at c12
    split_ifs at c13 <;> linarith
  have a13 : S.B.Adj i₁ i₃ := by
    by_contra hn
    rw [ite_eq_right hn] at c13
    split_ifs at c12
    linarith
  have a23 : S.B.Adj i₂ i₃ := by
    by_contra hn
    rw [ite_eq_right hn] at c23
    split_ifs at c21 <;> linarith
  have hU : ∀ x, x ∉ S.U := by
    intro x hx
    obtain ⟨p, hp, q, hq, hpq, ⟨y, hy, hadj⟩, tq⟩ := hP.touches_two x hx
    have hyU := S.mem_U_of_reach hx hy
    rw [hN] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ht1.1 y hyU hadj.symm
    · exact ht2.1 y hyU hadj.symm
    · exact ht3.1 y hyU hadj.symm
  have hall : ∀ z, z = S.v ∨ z = i₁ ∨ z = i₂ ∨ z = i₃ := by
    intro z
    rcases S.mem_cases z with h | h | h
    · exact Or.inl h
    · rw [hN] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      tauto
    · exact absurd h (hU z)
  exact iso_chain2 S.B 2 S.v i₁ i₂ i₃ (S.ne_v_of_mem_N₁ m1).symm (S.ne_v_of_mem_N₁ m2).symm
    (S.ne_v_of_mem_N₁ m3).symm h12 h13 h23 hall (S.mem_N.1 m2) (S.mem_N.1 m3) a12 a13
    (by simpa using S.mem_N.1 m1) (by simpa using a23)

end Setup

end Jac8
