/-
  Jacobians of simple graphs of exponent dividing eight: the main theorems.
-/
import Jac8.Basic
import Jac8.Potential
import Jac8.Harmonic
import Jac8.Boundary
import Jac8.DegFour
import Jac8.ChainStructure
import Jac8.GraphF
import Jac8.GraphD
import Jac8.Cycle
import Jac8.SmallJac
import Jac8.ChainJac
import Jac8.Group
import Jac8.Wedge

namespace Jac8

universe u

/-! ### The classification of the 2-connected graphs (Sections 4–7) -/

section Classification

variable {V : Type u} [Fintype V]

theorem exists_max_dg (G : SimpleGraph V) [Nonempty V] : ∃ v, ∀ x, dg G x ≤ dg G v := by
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ (dg G) Finset.univ_nonempty
  exact ⟨v, fun x => hv x (Finset.mem_univ x)⟩

theorem TwoConn.connected {G : SimpleGraph V} (h : TwoConn G) : G.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by have := h.1; omega)
  exact ⟨fun x y => h.conn x y⟩

/-- A 2-connected graph whose Jacobian is annihilated by `8` is one of the listed graphs. -/
theorem block_classification (B : SimpleGraph V) (h2 : TwoConn B) (hk : Killed8 B) : InList B := by
  have hpot : Pot8 B := (killed8_iff_pot8 B).1 hk
  have : Nonempty V := Fintype.card_pos_iff.1 (by have := h2.1; omega)
  obtain ⟨v, hv⟩ := exists_max_dg B
  let S : Setup V := ⟨B, h2, hpot, v, hv⟩
  have hP : S.PotFacts := S.potFacts
  have hH : S.HarmFacts := S.harmFacts hP
  have hSd : S.d = dg B v := rfl
  have hd7 : S.d ≤ 7 := hP.d_le
  by_cases h7 : S.d = 7
  · exact Or.inr (Or.inr (Or.inl (hP.d_seven h7)))
  by_cases hle2 : S.d ≤ 2
  · -- maximum degree two: a cycle
    obtain ⟨n, hn, ⟨e⟩⟩ := cycle_of_maxdeg_two B h2 (fun x => (hv x).trans hle2)
    have hdvd : n ∣ 8 := cycle_killed8_dvd n hn (hk.of_iso e)
    have hn8 : n ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
    have h48 : n = 4 ∨ n = 8 := by
      interval_cases n <;> omega
    rcases h48 with rfl | rfl
    · exact Or.inl ⟨e⟩
    · exact Or.inr (Or.inl ⟨e⟩)
  have h3 : 3 ≤ S.d := by omega
  have h6 : S.d ≤ 6 := by omega
  rcases S.lem51 hP hH h3 h6 with hu | ⟨hd3, hsh | hsh | hsh⟩
  · -- the weights form a unit matching
    have hs : S.Std := ⟨h3, h6, hu, fun h5 => S.lem53a hP hH h5 hu⟩
    have h5 : S.Sec5Facts := S.sec5Facts hP hH hs
    have hd4 : S.d ≤ 4 := h5.d_le_four
    rcases (by omega : S.d = 3 ∨ S.d = 4) with hd | hd
    · by_cases hm : ∃ i j, S.Matched i j
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (S.iso_F hP hH hs h5 hd hm)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (S.iso_D hP hH hs h5 hd (fun i j hij => hm ⟨i, j, hij⟩)))))
    · -- maximum degree four: Lemma 6.1 at every vertex of degree four, then Proposition 6.2
      have hmax4 : ∀ x, dg B x ≤ 4 := fun x => (hv x).trans (le_of_eq hd)
      have hloc : ∀ w, dg B w = 4 → Local4 B w := by
        intro w hw
        have hwmax : ∀ x, dg B x ≤ dg B w := fun x => by rw [hw]; exact hmax4 x
        let S' : Setup V := ⟨B, h2, hpot, w, hwmax⟩
        have hP' : S'.PotFacts := S'.potFacts
        have hH' : S'.HarmFacts := S'.harmFacts hP'
        have hd' : S'.d = 4 := hw
        rcases S'.lem51 hP' hH' (by omega) (by omega) with hu' | ⟨hd3', _⟩
        · have hs' : S'.Std := ⟨by omega, by omega, hu', fun h5' => absurd h5' (by omega)⟩
          exact S'.local4 hP' hH' hs' (S'.sec5Facts hP' hH' hs') hd'
        · omega
      obtain ⟨m, e, hm, he, hiso⟩ := chain_of_local4 B h2.connected hmax4 ⟨v, hd⟩ hloc
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m, e, by omega, he, hiso⟩))))
  · exact absurd hsh (S.lem53b hP hH hd3)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨2, 1, le_refl 2, by norm_num, S.lem53c hP hH hd3 hsh⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨2, 2, le_refl 2, le_refl 2, S.lem53d hP hH hd3 hsh⟩))))

end Classification

/-! ### The Jacobians of the listed graphs (Table 1) -/

/-- The condition of Theorem 1.2 on a profile: `u ≤ 2h` and `u ≠ 2h - 1`. -/
def Good (h u : ℕ) : Prop := u ≤ 2 * h ∧ u + 1 ≠ 2 * h

theorem Good.zero : Good 0 0 := ⟨by omega, by omega⟩

theorem Good.add {h u h' u' : ℕ} (a : Good h u) (b : Good h' u') : Good (h + h') (u + u') := by
  unfold Good at *
  omega

/-- Every listed graph has Jacobian `(ℤ/8)^h × (ℤ/4)^a × (ℤ/2)^u` with `u ≤ 2h`, `u ≠ 2h - 1`. -/
theorem inList_profile {W : Type u} [Fintype W] (B : SimpleGraph W) (hB : InList B) :
    ∃ h a u, Nonempty (Jac B ≃+ grp h a u) ∧ Good h u := by
  rcases hB with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨m, e', hm, he, ⟨e⟩⟩
  · obtain ⟨f⟩ := cycle4_jac
    exact ⟨0, 1, 0, ⟨(Jac.congr e).trans f⟩, by unfold Good; omega⟩
  · obtain ⟨f⟩ := cycle8_jac
    exact ⟨1, 0, 0, ⟨(Jac.congr e).trans f⟩, by unfold Good; omega⟩
  · obtain ⟨f⟩ := K8_jac
    exact ⟨6, 0, 0, ⟨(Jac.congr e).trans f⟩, by unfold Good; omega⟩
  · obtain ⟨f⟩ := graphD_jac
    exact ⟨2, 0, 1, ⟨(Jac.congr e).trans f⟩, by unfold Good; omega⟩
  · obtain ⟨f⟩ := graphF_jac
    exact ⟨2, 0, 0, ⟨(Jac.congr e).trans f⟩, by unfold Good; omega⟩
  · rcases Nat.even_or_odd m with hev | hodd
    · have hev' := hev
      obtain ⟨k, hk⟩ := hev
      interval_cases e'
      · obtain ⟨f⟩ := chain_jac_e0_even m hm hev'
        exact ⟨m - 2, 1, 0, ⟨(Jac.congr e).trans f⟩, by unfold Good; omega⟩
      · obtain ⟨f⟩ := chain_jac_e1 m hm
        exact ⟨m - 1, 0, 0, ⟨(Jac.congr e).trans f⟩, by unfold Good; omega⟩
      · obtain ⟨f⟩ := chain_jac_e2_even m hm hev'
        exact ⟨m - 2, 2, 0, ⟨(Jac.congr e).trans f⟩, by unfold Good; omega⟩
    · have hodd' := hodd
      obtain ⟨k, hk⟩ := hodd
      have hm3 : 3 ≤ m := by omega
      interval_cases e'
      · obtain ⟨f⟩ := chain_jac_e0_odd m hm3 hodd'
        exact ⟨m - 2, 0, 2, ⟨(Jac.congr e).trans f⟩, by unfold Good; omega⟩
      · obtain ⟨f⟩ := chain_jac_e1 m hm
        exact ⟨m - 1, 0, 0, ⟨(Jac.congr e).trans f⟩, by unfold Good; omega⟩
      · obtain ⟨f⟩ := chain_jac_e2_odd m hm3 hodd'
        exact ⟨m - 1, 0, 1, ⟨(Jac.congr e).trans f⟩, by unfold Good; omega⟩

/-- The Jacobian of every listed graph is annihilated by `8`. -/
theorem inList_killed8 {W : Type u} [Fintype W] (B : SimpleGraph W) (hB : InList B) :
    Killed8 B := by
  obtain ⟨h, a, u, ⟨e⟩, _⟩ := inList_profile B hB
  exact Killed8.of_equiv e (grp_killed h a u)

/-- **Theorem 1.1 for 2-connected graphs.** A 2-connected graph has Jacobian annihilated by
`8` if and only if it is one of `C₄`, `C₈`, `K₈`, `D`, `F` or a chain `Γ_m^e`. -/
theorem twoConn_killed8_iff {V : Type u} [Fintype V] (B : SimpleGraph V) (h2 : TwoConn B) :
    Killed8 B ↔ InList B :=
  ⟨block_classification B h2, inList_killed8 B⟩

/-! ### Theorem 1.2 -/

/-- Necessity in Theorem 1.2, for graphs on an arbitrary finite vertex type. -/
theorem profile_necessary {V : Type u} [Fintype V] (G : SimpleGraph V) (hc : G.Connected)
    {h a u : ℕ} (e : Jac G ≃+ grp h a u) : u ≤ 2 * h ∧ u + 1 ≠ 2 * h := by
  have hk : Killed8 G := Killed8.of_equiv e (grp_killed h a u)
  obtain ⟨h', a', u', ⟨e'⟩, hgood⟩ :=
    profile_induction.{u} Good Good.zero (fun _ _ _ _ x y => x.add y)
      (fun B hB hkB => inList_profile B (block_classification B hB hkB)) G hc hk
  obtain ⟨rfl, rfl, rfl⟩ := grp_profile_unique (e.symm.trans e')
  exact hgood

theorem Realizable.cast {h a u h' a' u' : ℕ} (hh : h = h') (ha : a = a') (hu : u = u')
    (r : Realizable (grp h a u)) : Realizable (grp h' a' u') := by
  subst hh ha hu
  exact r

theorem Realizable.grp_add {h a u h' a' u' : ℕ} (r : Realizable (grp h a u))
    (r' : Realizable (grp h' a' u')) : Realizable (grp (h + h') (a + a') (u + u')) := by
  obtain ⟨e⟩ := grp_prod h a u h' a' u'
  exact (r.prod r').of_equiv e

theorem Realizable.grp_mul {h a u : ℕ} (r : Realizable (grp h a u)) :
    ∀ n : ℕ, Realizable (grp (n * h) (n * a) (n * u))
  | 0 => (Realizable.trivial (grp 0 0 0)).cast (by omega) (by omega) (by omega)
  | n + 1 => ((Realizable.grp_mul r n).grp_add r).cast (by ring) (by ring) (by ring)

theorem reachable_of_adj_chain {V : Type*} {G : SimpleGraph V} {r x y : V}
    (h : G.Reachable r y) (hxy : G.Adj y x) : G.Reachable r x :=
  h.trans hxy.reachable

theorem cycle4_connected : (SimpleGraph.cycleGraph 4).Connected :=
  SimpleGraph.connected_cycleGraph_add_one

theorem cycle8_connected : (SimpleGraph.cycleGraph 8).Connected :=
  SimpleGraph.connected_cycleGraph_add_one

theorem chain30_connected : (chain 3 0).Connected := by
  have h0 : (chain 3 0).Reachable (0, false) (0, false) := SimpleGraph.Reachable.refl _
  have h1 : (chain 3 0).Reachable (0, false) (1, false) :=
    reachable_of_adj_chain h0 (by decide)
  have h1' : (chain 3 0).Reachable (0, false) (1, true) :=
    reachable_of_adj_chain h0 (by decide)
  have h0' : (chain 3 0).Reachable (0, false) (0, true) :=
    reachable_of_adj_chain h1 (by decide)
  have h2 : (chain 3 0).Reachable (0, false) (2, false) :=
    reachable_of_adj_chain h1 (by decide)
  have h2' : (chain 3 0).Reachable (0, false) (2, true) :=
    reachable_of_adj_chain h1 (by decide)
  have hall : ∀ x, (chain 3 0).Reachable (0, false) x := by
    rintro ⟨i, b⟩
    fin_cases i <;> cases b <;> assumption
  exact ⟨fun x y => (hall x).symm.trans (hall y)⟩

theorem graphD_connected : graphD.Connected := by
  have h0 : graphD.Reachable 0 0 := SimpleGraph.Reachable.refl _
  have h4 : graphD.Reachable 0 4 := reachable_of_adj_chain h0 (by decide)
  have h5 : graphD.Reachable 0 5 := reachable_of_adj_chain h0 (by decide)
  have h6 : graphD.Reachable 0 6 := reachable_of_adj_chain h0 (by decide)
  have h1 : graphD.Reachable 0 1 := reachable_of_adj_chain h4 (by decide)
  have h2 : graphD.Reachable 0 2 := reachable_of_adj_chain h5 (by decide)
  have h3 : graphD.Reachable 0 3 := reachable_of_adj_chain h6 (by decide)
  have h7 : graphD.Reachable 0 7 := reachable_of_adj_chain h1 (by decide)
  have h8 : graphD.Reachable 0 8 := reachable_of_adj_chain h1 (by decide)
  have h9 : graphD.Reachable 0 9 := reachable_of_adj_chain h2 (by decide)
  have hall : ∀ x, graphD.Reachable 0 x := by
    intro x
    fin_cases x <;> assumption
  exact ⟨fun x y => (hall x).symm.trans (hall y)⟩

/-- Sufficiency in Theorem 1.2: the one-point union of `a` copies of `C₄`, `h - t - 2ε` copies
of `C₈`, `t` copies of `K_{2,4} = Γ₃⁰` and `ε` copies of `D`, where `u = 2t + ε`. -/
theorem profile_sufficient {h a u : ℕ} (h1 : u ≤ 2 * h) (h2 : u + 1 ≠ 2 * h) :
    Realizable (grp h a u) := by
  obtain ⟨f4⟩ := cycle4_jac
  obtain ⟨f8⟩ := cycle8_jac
  obtain ⟨fK⟩ := chain_jac_e0_odd 3 (le_refl 3) (by decide)
  obtain ⟨fD⟩ := graphD_jac
  have r4 : Realizable (grp 0 1 0) := Realizable.of_graph _ cycle4_connected f4
  have r8 : Realizable (grp 1 0 0) := Realizable.of_graph _ cycle8_connected f8
  have rK : Realizable (grp 1 0 2) := Realizable.of_graph _ chain30_connected fK
  have rD : Realizable (grp 2 0 1) := Realizable.of_graph _ graphD_connected fD
  have key := (((r4.grp_mul a).grp_add (r8.grp_mul (h - u / 2 - 2 * (u % 2)))).grp_add
    (rK.grp_mul (u / 2))).grp_add (rD.grp_mul (u % 2))
  have hmod : u % 2 = 0 ∨ u % 2 = 1 := Nat.mod_two_eq_zero_or_one u
  refine key.cast ?_ ?_ ?_ <;> omega

/-- **Theorem 1.2.** The group `(ℤ/8)^h × (ℤ/4)^a × (ℤ/2)^u` is the Jacobian of a finite connected
simple graph if and only if `u ≤ 2h` and `u ≠ 2h - 1`. -/
theorem jacobian_groups (h a u : ℕ) :
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ Nonempty (Jac G ≃+ grp h a u))
      ↔ (u ≤ 2 * h ∧ u + 1 ≠ 2 * h) := by
  constructor
  · rintro ⟨V, _, G, hc, ⟨e⟩⟩
    exact profile_necessary G hc e
  · rintro ⟨h1, h2⟩
    exact profile_sufficient h1 h2

/-- **Corollary 1.3 (a).** For `k ≥ 1` the group `(ℤ/4)^a × (ℤ/2)^k` is not the Jacobian of a
simple graph. -/
theorem not_realizable_four_two (a k : ℕ) (hk : 1 ≤ k) {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) : IsEmpty (Jac G ≃+ grp 0 a k) :=
  ⟨fun e => by have := profile_necessary G hc e; omega⟩

/-- **Corollary 1.3 (b).** `(ℤ/2)^k × (ℤ/8)^h × (ℤ/4)^a` is the Jacobian of a simple graph if and
only if `k ≤ 2h` and `k ≠ 2h - 1`; in particular for `k = 2h`, and for no `k > 2h`. -/
theorem realizable_two_h (h a : ℕ) :
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ Nonempty (Jac G ≃+ grp h a (2 * h))) ∧
    ∀ k, 2 * h < k → ¬ ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ Nonempty (Jac G ≃+ grp h a k) := by
  refine ⟨(jacobian_groups h a (2 * h)).2 ⟨le_refl _, by omega⟩, fun k hk hex => ?_⟩
  have := (jacobian_groups h a k).1 hex
  omega

end Jac8
