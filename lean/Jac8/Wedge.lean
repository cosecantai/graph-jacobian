/-
  One-point unions, cut vertices and the reduction of the classification of the groups to
  2-connected graphs (Lemma 2.1 and the proof of Theorem 1.2 in Section 8).
-/
import Jac8.Basic

universe u

namespace Jac8

/-! ### (6) `grp` is additive in the profile -/

/-- Functions on `Fin (m + n)` split into functions on `Fin m` and on `Fin n`. -/
def finAddEquiv (α : Type*) [AddCommGroup α] (m n : ℕ) :
    (Fin m → α) × (Fin n → α) ≃+ (Fin (m + n) → α) where
  toFun p := Fin.append p.1 p.2
  invFun f := (fun i => f (Fin.castAdd n i), fun i => f (Fin.natAdd m i))
  left_inv p := by
    ext i <;> simp
  right_inv f := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  map_add' p q := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- (6) `grp` is additive in the profile. -/
theorem grp_prod (h a u h' a' u' : ℕ) :
    Nonempty (grp h a u × grp h' a' u' ≃+ grp (h + h') (a + a') (u + u')) :=
  ⟨(AddEquiv.prodProdProdComm _ _ _ _).trans
    ((finAddEquiv (ZMod 8) h h').prodCongr
      ((AddEquiv.prodProdProdComm _ _ _ _).trans
        ((finAddEquiv (ZMod 4) a a').prodCongr (finAddEquiv (ZMod 2) u u'))))⟩

/-- Two trivial groups are isomorphic. -/
theorem addEquiv_of_subsingleton (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    [Subsingleton A] [Subsingleton B] : Nonempty (A ≃+ B) :=
  ⟨{ toFun := fun _ => 0
     invFun := fun _ => 0
     left_inv := fun _ => Subsingleton.elim _ _
     right_inv := fun _ => Subsingleton.elim _ _
     map_add' := fun _ _ => Subsingleton.elim _ _ }⟩

/-- The factors of a product annihilated by `8` are annihilated by `8`. -/
theorem killed8_of_prod {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (e : A ≃+ B × C) (hA : ∀ a : A, (8 : ℕ) • a = 0) :
    (∀ b : B, (8 : ℕ) • b = 0) ∧ (∀ c : C, (8 : ℕ) • c = 0) := by
  constructor
  · intro b
    have h2 := congrArg e (hA (e.symm (b, 0)))
    rw [map_nsmul, e.apply_symm_apply, map_zero] at h2
    have h3 := congrArg Prod.fst h2
    simpa using h3
  · intro c
    have h2 := congrArg e (hA (e.symm (0, c)))
    rw [map_nsmul, e.apply_symm_apply, map_zero] at h2
    have h3 := congrArg Prod.snd h2
    simpa using h3

/-! ### (2) Graphs with at most two vertices -/

theorem lap_surj_of_card_le_two {V : Type u} [Fintype V] (G : SimpleGraph V) (hc : G.Connected)
    (h : Fintype.card V ≤ 2) (w : zeroSum V) : ∃ z, lap G z = (w : V → ℤ) := by
  classical
  obtain ⟨x⟩ := hc.nonempty
  have hw : ∑ t, (w : V → ℤ) t = 0 := w.2
  by_cases hx : ∀ y, y = x
  · refine ⟨0, ?_⟩
    rw [map_zero]
    funext y
    have hu : (Finset.univ : Finset V) = {x} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun y _ => hx y⟩
    rw [hu, Finset.sum_singleton] at hw
    rw [hx y, hw]
    rfl
  · push Not at hx
    obtain ⟨y, hy⟩ := hx
    have hall : ∀ t, t = x ∨ t = y := by
      intro t
      by_contra hcon
      push Not at hcon
      have h3 : ({x, y, t} : Finset V).card = 3 :=
        Finset.card_eq_three.2 ⟨x, y, t, Ne.symm hy, Ne.symm hcon.1, Ne.symm hcon.2, rfl⟩
      have := Finset.card_le_univ ({x, y, t} : Finset V)
      omega
    have huniv : (Finset.univ : Finset V) = {x, y} := by
      symm
      rw [Finset.eq_univ_iff_forall]
      intro t
      rcases hall t with rfl | rfl <;> simp
    have hadj : G.Adj x y := by
      obtain ⟨p⟩ := hc.preconnected x y
      obtain ⟨z, hxz, -, -⟩ := p.exists_eq_cons_of_ne (Ne.symm hy)
      rcases hall z with rfl | rfl
      · exact absurd hxz (G.loopless.irrefl _)
      · exact hxz
    rw [huniv, Finset.sum_pair (Ne.symm hy)] at hw
    refine ⟨fun t => if t = x then (w : V → ℤ) x else 0, ?_⟩
    funext t
    rw [lap_apply', huniv, Finset.sum_pair (Ne.symm hy)]
    rcases hall t with rfl | rfl
    · simp [hadj, hy]
    · simp [hadj.symm, hy]
      omega

/-- (2) A connected graph with at most two vertices has trivial Jacobian. -/
theorem jac_subsingleton {V : Type u} [Fintype V] (G : SimpleGraph V) (hc : G.Connected)
    (h : Fintype.card V ≤ 2) : Subsingleton (Jac G) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨wa, rfl⟩ := Jac.mk_surjective G a
  obtain ⟨wb, rfl⟩ := Jac.mk_surjective G b
  rw [Jac.mk_eq_zero.2 (lap_surj_of_card_le_two G hc h wa),
    Jac.mk_eq_zero.2 (lap_surj_of_card_le_two G hc h wb)]

/-! ### (1) One-point unions -/

section Wedge

variable {V : Type u} [Fintype V]

/-- A sum over a subtype of a function that vanishes outside. -/
theorem sum_subtype_eq (S : Set V) [Fintype S] (g : V → ℤ) (hg : ∀ x, x ∉ S → g x = 0) :
    ∑ s : S, g s.1 = ∑ x, g x := by
  classical
  exact (Finset.sum_subtype S.toFinset (fun x => Set.mem_toFinset) g).symm.trans
    (Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hg x (by simpa using hx)))

/-- Two functions with the same sum that agree off `v` are equal. -/
theorem eq_of_sum_eq_of_ne {W : Type*} [Fintype W] (v : W) (f g : W → ℤ)
    (hs : ∑ x, f x = ∑ x, g x) (h : ∀ x, x ≠ v → f x = g x) : f = g := by
  classical
  have hf := Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)
  have hg := Finset.add_sum_erase Finset.univ g (Finset.mem_univ v)
  have he : ∑ x ∈ Finset.univ.erase v, f x = ∑ x ∈ Finset.univ.erase v, g x :=
    Finset.sum_congr rfl fun x hx => h x (Finset.ne_of_mem_erase hx)
  funext x
  by_cases hx : x = v
  · subst hx
    linarith
  · exact h x hx

theorem lap_const (G : SimpleGraph V) (c : ℤ) : lap G (fun _ => c) = 0 := by
  funext x
  simp [lap_apply]

/-- If all neighbours of `x ∈ S` lie in `S`, the Laplacian of the induced graph at `x` is the
Laplacian of `G` at `x`. -/
theorem lap_induce (G : SimpleGraph V) (S : Set V) [Fintype S] (z : V → ℤ) (x : S)
    (hx : ∀ y, G.Adj x.1 y → y ∈ S) :
    lap (G.induce S) (fun s => z s.1) x = lap G z x.1 := by
  classical
  rw [lap_apply', lap_apply']
  exact sum_subtype_eq S (fun y => if G.Adj x.1 y then z x.1 - z y else 0)
    (fun y hy => if_neg fun h => hy (hx y h))

open Classical in
/-- Restriction to `S`, corrected at `v` so that the coordinate sum vanishes. -/
noncomputable def restr (S : Set V) [Fintype S] (v : S) : (V → ℤ) →+ zeroSum S where
  toFun w := ⟨fun s => w s.1 - (if s = v then ∑ t : S, w t.1 else 0), by
    rw [mem_zeroSum, Finset.sum_sub_distrib]
    simp⟩
  map_zero' := by
    apply Subtype.ext
    funext s
    simp
  map_add' w w' := by
    apply Subtype.ext
    funext s
    simp only [Pi.add_apply, AddSubgroup.coe_add, Finset.sum_add_distrib]
    split_ifs <;> ring

omit [Fintype V] in
theorem restr_apply_of_ne (S : Set V) [Fintype S] (v : S) (w : V → ℤ) (s : S) (hs : s ≠ v) :
    (restr S v w : S → ℤ) s = w s.1 := by
  classical
  change w s.1 - (if s = v then ∑ t : S, w t.1 else 0) = w s.1
  rw [if_neg hs, sub_zero]

/-- The restriction of a Laplacian image is the Laplacian image of the restriction. -/
theorem restr_lap (G : SimpleGraph V) (S : Set V) [Fintype S] (v : S)
    (hcl : ∀ s : S, s ≠ v → ∀ y, G.Adj s.1 y → y ∈ S) (z : V → ℤ) :
    lap (G.induce S) (fun s => z s.1) = (restr S v (lap G z) : S → ℤ) := by
  refine eq_of_sum_eq_of_ne v _ _ ?_ (fun s hs => ?_)
  · rw [sum_lap]
    exact (mem_zeroSum.1 (restr S v (lap G z)).2).symm
  · rw [restr_apply_of_ne _ _ _ _ hs]
    exact lap_induce G S z s (hcl s hs)

open Classical in
/-- Extension by zero. -/
noncomputable def ext0 (S : Set V) (f : S → ℤ) : V → ℤ :=
  fun x => if h : x ∈ S then f ⟨x, h⟩ else 0

omit [Fintype V] in
theorem ext0_apply_mem (S : Set V) (f : S → ℤ) (s : S) : ext0 S f s.1 = f s := by
  unfold ext0
  rw [dif_pos s.2]

omit [Fintype V] in
theorem ext0_apply_not_mem (S : Set V) (f : S → ℤ) (x : V) (hx : x ∉ S) : ext0 S f x = 0 := by
  unfold ext0
  rw [dif_neg hx]

theorem sum_ext0 (S : Set V) [Fintype S] (f : S → ℤ) : ∑ x, ext0 S f x = ∑ s : S, f s := by
  rw [← sum_subtype_eq S (ext0 S f) (fun x hx => ext0_apply_not_mem S f x hx)]
  exact Finset.sum_congr rfl fun s _ => ext0_apply_mem S f s

end Wedge

/-- (1) One-point unions: if `V = S₁ ∪ S₂`, `S₁ ∩ S₂ = {v}` and there are no edges between
`S₁ \ {v}` and `S₂ \ {v}`, the Jacobian is the product of the Jacobians of the induced subgraphs. -/
theorem jac_wedge {V : Type u} [Fintype V] (G : SimpleGraph V) (v : V) (S₁ S₂ : Set V)
    [Fintype S₁] [Fintype S₂] (h1 : v ∈ S₁) (h2 : v ∈ S₂) (hcov : S₁ ∪ S₂ = Set.univ)
    (hint : S₁ ∩ S₂ = {v}) (hno : ∀ x ∈ S₁, ∀ y ∈ S₂, G.Adj x y → x = v ∨ y = v) :
    Nonempty (Jac G ≃+ Jac (G.induce S₁) × Jac (G.induce S₂)) := by
  classical
  have hmem : ∀ x, x ∈ S₁ ∨ x ∈ S₂ := fun x => by
    have : x ∈ S₁ ∪ S₂ := hcov ▸ Set.mem_univ x
    exact this
  have hboth : ∀ x, x ∈ S₁ → x ∈ S₂ → x = v := fun x hx1 hx2 => by
    have : x ∈ S₁ ∩ S₂ := ⟨hx1, hx2⟩
    rw [hint] at this
    exact this
  have hcl₁ : ∀ s : S₁, s ≠ ⟨v, h1⟩ → ∀ y, G.Adj s.1 y → y ∈ S₁ := by
    intro s hs y hy
    rcases hmem y with h | h
    · exact h
    · rcases hno s.1 s.2 y h hy with h' | h'
      · exact absurd (Subtype.ext h') hs
      · exact h' ▸ h1
  have hcl₂ : ∀ s : S₂, s ≠ ⟨v, h2⟩ → ∀ y, G.Adj s.1 y → y ∈ S₂ := by
    intro s hs y hy
    rcases hmem y with h | h
    · rcases hno y h s.1 s.2 hy.symm with h' | h'
      · exact h' ▸ h2
      · exact absurd (Subtype.ext h') hs
    · exact h
  let φ₁ : zeroSum V →+ Jac (G.induce S₁) :=
    (Jac.mk (G.induce S₁)).comp ((restr S₁ ⟨v, h1⟩).comp (zeroSum V).subtype)
  let φ₂ : zeroSum V →+ Jac (G.induce S₂) :=
    (Jac.mk (G.induce S₂)).comp ((restr S₂ ⟨v, h2⟩).comp (zeroSum V).subtype)
  refine ⟨Jac.equivOfKer G (φ₁.prod φ₂) ?_ ?_ ?_⟩
  · -- surjectivity
    rintro ⟨j₁, j₂⟩
    obtain ⟨w₁, rfl⟩ := Jac.mk_surjective _ j₁
    obtain ⟨w₂, rfl⟩ := Jac.mk_surjective _ j₂
    have hsum : ext0 S₁ w₁ + ext0 S₂ w₂ ∈ zeroSum V := by
      rw [mem_zeroSum]
      simp only [Pi.add_apply, Finset.sum_add_distrib, sum_ext0]
      rw [mem_zeroSum.1 w₁.2, mem_zeroSum.1 w₂.2, add_zero]
    refine ⟨⟨_, hsum⟩, ?_⟩
    have e₁ : restr S₁ ⟨v, h1⟩ (ext0 S₁ w₁ + ext0 S₂ w₂) = w₁ := by
      apply Subtype.ext
      refine eq_of_sum_eq_of_ne ⟨v, h1⟩ _ _ ?_ (fun s hs => ?_)
      · rw [mem_zeroSum.1 w₁.2]
        exact mem_zeroSum.1 (restr S₁ ⟨v, h1⟩ _).2
      · rw [restr_apply_of_ne _ _ _ _ hs, Pi.add_apply, ext0_apply_mem,
          ext0_apply_not_mem S₂ _ _ (fun h => hs (Subtype.ext (hboth _ s.2 h))), add_zero]
    have e₂ : restr S₂ ⟨v, h2⟩ (ext0 S₁ w₁ + ext0 S₂ w₂) = w₂ := by
      apply Subtype.ext
      refine eq_of_sum_eq_of_ne ⟨v, h2⟩ _ _ ?_ (fun s hs => ?_)
      · rw [mem_zeroSum.1 w₂.2]
        exact mem_zeroSum.1 (restr S₂ ⟨v, h2⟩ _).2
      · rw [restr_apply_of_ne _ _ _ _ hs, Pi.add_apply, ext0_apply_mem,
          ext0_apply_not_mem S₁ _ _ (fun h => hs (Subtype.ext (hboth _ h s.2))), zero_add]
    exact Prod.ext (congrArg (Jac.mk (G.induce S₁)) e₁) (congrArg (Jac.mk (G.induce S₂)) e₂)
  · -- the Laplacian image is killed
    intro z
    have a₁ : φ₁ (lapZ G z) = 0 := by
      change Jac.mk (G.induce S₁) (restr S₁ ⟨v, h1⟩ (lap G z)) = 0
      rw [Jac.mk_eq_zero]
      exact ⟨fun s => z s.1, restr_lap G S₁ ⟨v, h1⟩ hcl₁ z⟩
    have a₂ : φ₂ (lapZ G z) = 0 := by
      change Jac.mk (G.induce S₂) (restr S₂ ⟨v, h2⟩ (lap G z)) = 0
      rw [Jac.mk_eq_zero]
      exact ⟨fun s => z s.1, restr_lap G S₂ ⟨v, h2⟩ hcl₂ z⟩
    exact Prod.ext a₁ a₂
  · -- the kernel
    intro w hw
    have hw₁ : Jac.mk (G.induce S₁) (restr S₁ ⟨v, h1⟩ w) = 0 := congrArg Prod.fst hw
    have hw₂ : Jac.mk (G.induce S₂) (restr S₂ ⟨v, h2⟩ w) = 0 := congrArg Prod.snd hw
    obtain ⟨z₁, hz₁⟩ := Jac.mk_eq_zero.1 hw₁
    obtain ⟨z₂, hz₂⟩ := Jac.mk_eq_zero.1 hw₂
    obtain ⟨z, hz⟩ : ∃ z : V → ℤ, ∀ x, z x = if h : x ∈ S₁ then z₁ ⟨x, h⟩ else
        if h' : x ∈ S₂ then z₂ ⟨x, h'⟩ + (z₁ ⟨v, h1⟩ - z₂ ⟨v, h2⟩) else 0 := ⟨_, fun _ => rfl⟩
    have hzS₁ : (fun s : S₁ => z s.1) = z₁ := by
      funext s
      rw [hz, dif_pos s.2]
    have hzS₂ : (fun s : S₂ => z s.1) = z₂ + fun _ => (z₁ ⟨v, h1⟩ - z₂ ⟨v, h2⟩) := by
      funext s
      rw [hz, Pi.add_apply]
      by_cases hs : s.1 ∈ S₁
      · have e : s = ⟨v, h2⟩ := Subtype.ext (hboth _ hs s.2)
        subst e
        rw [dif_pos hs]
        ring
      · rw [dif_neg hs, dif_pos s.2]
    refine ⟨z, ?_⟩
    refine eq_of_sum_eq_of_ne v _ _ ?_ (fun x hx => ?_)
    · rw [sum_lap]
      exact (mem_zeroSum.1 w.2).symm
    · rcases hmem x with h | h
      · have hne : (⟨x, h⟩ : S₁) ≠ ⟨v, h1⟩ := fun e => hx (congrArg Subtype.val e)
        have key := lap_induce G S₁ z ⟨x, h⟩ (hcl₁ _ hne)
        rw [hzS₁, hz₁, restr_apply_of_ne _ _ _ _ hne] at key
        exact key.symm
      · have hne : (⟨x, h⟩ : S₂) ≠ ⟨v, h2⟩ := fun e => hx (congrArg Subtype.val e)
        have key := lap_induce G S₂ z ⟨x, h⟩ (hcl₂ _ hne)
        rw [hzS₂, map_add, lap_const, add_zero, hz₂, restr_apply_of_ne _ _ _ _ hne] at key
        exact key.symm

/-! ### (3) Cut vertices -/

section Cut

variable {V : Type u} (G : SimpleGraph V)

/-- `a` and `b` are joined by a walk that avoids `v`. -/
def Avoid (v a b : V) : Prop := ∃ p : G.Walk a b, v ∉ p.support

variable {G}

theorem Avoid.refl {v a : V} (h : a ≠ v) : Avoid G v a a :=
  ⟨.nil, by simpa using h.symm⟩

theorem Avoid.symm {v a b : V} (h : Avoid G v a b) : Avoid G v b a := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by simpa using hp⟩

theorem Avoid.trans {v a b c : V} (h : Avoid G v a b) (h' : Avoid G v b c) : Avoid G v a c := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨p.append q, by rw [SimpleGraph.Walk.mem_support_append_iff]; tauto⟩

theorem Avoid.ne_right {v a b : V} (h : Avoid G v a b) : b ≠ v := by
  obtain ⟨p, hp⟩ := h
  intro e
  exact hp (e ▸ p.end_mem_support)

theorem Avoid.adj {v a b : V} (ha : a ≠ v) (hb : b ≠ v) (h : G.Adj a b) : Avoid G v a b :=
  ⟨SimpleGraph.Walk.cons h .nil, by simp [ha.symm, hb.symm]⟩

/-- Cutting a walk to `v` at its first visit to `v`: all earlier vertices are joined to the
starting point by walks avoiding `v`. -/
theorem exists_walk_first_visit (v : V) {a : V} (p : G.Walk a v) :
    ∃ p' : G.Walk a v, ∀ t ∈ p'.support, t ≠ v → Avoid G v t a := by
  induction p with
  | nil => exact ⟨.nil, fun t ht hne => absurd (by simpa using ht) hne⟩
  | @cons a c v h p ih =>
    by_cases hav : a = v
    · subst hav
      exact ⟨.nil, fun t ht hne => absurd (by simpa using ht) hne⟩
    · obtain ⟨p', hp'⟩ := ih
      refine ⟨.cons h p', fun t ht hne => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact Avoid.refl hne
      · have h1 := hp' t ht hne
        exact h1.trans (Avoid.adj h1.ne_right hav h.symm)

/-- A set containing `v` in which every vertex is joined to `v` by a walk inside the set
induces a connected graph. -/
theorem induce_connected_of_walks (S : Set V) (v : V) (hv : v ∈ S)
    (h : ∀ z ∈ S, ∃ p : G.Walk z v, ∀ t ∈ p.support, t ∈ S) : (G.induce S).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨v, hv⟩, fun ⟨z, hz⟩ => ?_⟩
  obtain ⟨p, hp⟩ := h z hz
  exact (p.induce S hp).reachable.symm

end Cut

open Classical in
/-- (3) A connected graph on at least three vertices that is not 2-connected splits at a cut
vertex. -/
theorem cut_vertex_split {V : Type u} [Fintype V] (G : SimpleGraph V) (hc : G.Connected)
    (h3 : 3 ≤ Fintype.card V) (hn : ¬ TwoConn G) :
    ∃ (v : V) (S₁ S₂ : Finset V), v ∈ S₁ ∧ v ∈ S₂ ∧ S₁ ∪ S₂ = Finset.univ ∧ S₁ ∩ S₂ = {v} ∧
      (∀ x ∈ S₁, ∀ y ∈ S₂, G.Adj x y → x = v ∨ y = v) ∧
      S₁.card < Fintype.card V ∧ S₂.card < Fintype.card V ∧
      (G.induce (S₁ : Set V)).Connected ∧ (G.induce (S₂ : Set V)).Connected := by
  have hex : ∃ v x y : V, x ≠ v ∧ y ≠ v ∧ ¬ Avoid G v x y := by
    by_contra hcon
    apply hn
    refine ⟨h3, fun v x y hx hy => ?_⟩
    by_contra h'
    exact hcon ⟨v, x, y, hx, hy, h'⟩
  obtain ⟨v, x, y, hx, hy, hxy⟩ := hex
  have hW : ∀ z, ∃ p : G.Walk z v, ∀ t ∈ p.support, t ≠ v → Avoid G v t z := fun z => by
    obtain ⟨p⟩ := hc.preconnected z v
    exact exists_walk_first_visit v p
  have hvC : ¬ Avoid G v x v := fun h => h.ne_right rfl
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : Finset V, ∀ z, z ∈ S₁ ↔ (Avoid G v x z ∨ z = v) :=
    ⟨Finset.univ.filter (fun z => Avoid G v x z ∨ z = v), fun z => by simp⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : Finset V, ∀ z, z ∈ S₂ ↔ ¬ Avoid G v x z :=
    ⟨Finset.univ.filter (fun z => ¬ Avoid G v x z), fun z => by simp⟩
  refine ⟨v, S₁, S₂, (hS₁ v).2 (Or.inr rfl), (hS₂ v).2 hvC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.eq_univ_iff_forall]
    intro z
    rw [Finset.mem_union, hS₁, hS₂]
    tauto
  · ext z
    rw [Finset.mem_inter, hS₁, hS₂, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · rintro rfl
      exact ⟨Or.inr rfl, hvC⟩
  · intro a ha b hb hab
    rw [hS₁] at ha
    rw [hS₂] at hb
    by_contra hcon
    push Not at hcon
    rcases ha with ha | ha
    · exact hb (ha.trans (Avoid.adj hcon.1 hcon.2 hab))
    · exact hcon.1 ha
  · refine Finset.card_lt_univ_of_notMem (x := y) ?_
    rw [hS₁]
    rintro (h | h)
    · exact hxy h
    · exact hy h
  · refine Finset.card_lt_univ_of_notMem (x := x) ?_
    rw [hS₂, not_not]
    exact Avoid.refl hx
  · refine induce_connected_of_walks (S₁ : Set V) v ((hS₁ v).2 (Or.inr rfl)) ?_
    intro z hz
    obtain ⟨p, hp⟩ := hW z
    refine ⟨p, fun t ht => (hS₁ t).2 ?_⟩
    by_cases htv : t = v
    · exact Or.inr htv
    · left
      rcases (hS₁ z).1 hz with h | h
      · exact h.trans (hp t ht htv).symm
      · exact absurd h (hp t ht htv).ne_right
  · refine induce_connected_of_walks (S₂ : Set V) v ((hS₂ v).2 hvC) ?_
    intro z hz
    obtain ⟨p, hp⟩ := hW z
    refine ⟨p, fun t ht => (hS₂ t).2 ?_⟩
    intro hxt
    by_cases htv : t = v
    · exact hvC (htv ▸ hxt)
    · exact (hS₂ z).1 hz (hxt.trans (hp t ht htv))

/-! ### (4) Induction over cut vertices -/

/-- (4) Induction over cut vertices. `Q h u` is a property of profiles that holds for the trivial
group and is additive; if every 2-connected graph with Jacobian killed by 8 has a Jacobian of the
form `grp h a u` with `Q h u`, then so has every connected graph with Jacobian killed by 8. -/
theorem profile_induction (Q : ℕ → ℕ → Prop) (hQ0 : Q 0 0)
    (hQadd : ∀ h u h' u', Q h u → Q h' u' → Q (h + h') (u + u'))
    (hblock : ∀ {W : Type u} [Fintype W] (B : SimpleGraph W), TwoConn B → Killed8 B →
      ∃ h a u, Nonempty (Jac B ≃+ grp h a u) ∧ Q h u) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), G.Connected → Killed8 G →
      ∃ h a u, Nonempty (Jac G ≃+ grp h a u) ∧ Q h u := by
  classical
  have key : ∀ n : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      G.Connected → Killed8 G → ∃ h a u, Nonempty (Jac G ≃+ grp h a u) ∧ Q h u := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V _ G hn hc hk
      by_cases h2 : Fintype.card V ≤ 2
      · have := jac_subsingleton G hc h2
        exact ⟨0, 0, 0, addEquiv_of_subsingleton _ _, hQ0⟩
      · by_cases htc : TwoConn G
        · exact hblock G htc hk
        · obtain ⟨v, S₁, S₂, hv1, hv2, hcov, hint, hno, hc1, hc2, hcon1, hcon2⟩ :=
            cut_vertex_split G hc (by omega) htc
          have hcov' : (S₁ : Set V) ∪ (S₂ : Set V) = Set.univ := by
            rw [← Finset.coe_union, hcov, Finset.coe_univ]
          have hint' : (S₁ : Set V) ∩ (S₂ : Set V) = {v} := by
            rw [← Finset.coe_inter, hint, Finset.coe_singleton]
          obtain ⟨e⟩ := jac_wedge G v (S₁ : Set V) (S₂ : Set V) hv1 hv2 hcov' hint'
            (fun x hx y hy => hno x hx y hy)
          obtain ⟨k1, k2⟩ := killed8_of_prod e hk
          have c1 : Fintype.card (S₁ : Set V) < n := by
            have : Fintype.card (S₁ : Set V) = S₁.card := Fintype.card_coe S₁
            omega
          have c2 : Fintype.card (S₂ : Set V) < n := by
            have : Fintype.card (S₂ : Set V) = S₂.card := Fintype.card_coe S₂
            omega
          obtain ⟨h₁, a₁, u₁, ⟨e₁⟩, q₁⟩ := ih _ c1 (S₁ : Set V) (G.induce (S₁ : Set V)) rfl hcon1 k1
          obtain ⟨h₂, a₂, u₂, ⟨e₂⟩, q₂⟩ := ih _ c2 (S₂ : Set V) (G.induce (S₂ : Set V)) rfl hcon2 k2
          obtain ⟨g⟩ := grp_prod h₁ a₁ u₁ h₂ a₂ u₂
          exact ⟨h₁ + h₂, a₁ + a₂, u₁ + u₂, ⟨(e.trans (e₁.prodCongr e₂)).trans g⟩,
            hQadd _ _ _ _ q₁ q₂⟩
  intro V _ G hc hk
  exact key _ V G rfl hc hk

/-! ### (5) Realizability -/

/-- `A` is the Jacobian of a connected finite simple graph. -/
def Realizable (A : Type*) [AddCommGroup A] : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ Nonempty (Jac G ≃+ A)

theorem Realizable.of_graph {V : Type} [Fintype V] (G : SimpleGraph V) (hc : G.Connected)
    {A : Type*} [AddCommGroup A] (e : Jac G ≃+ A) : Realizable A :=
  ⟨V, inferInstance, G, hc, ⟨e⟩⟩

theorem Realizable.of_equiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    Realizable A → Realizable B := by
  rintro ⟨V, _, G, hc, ⟨f⟩⟩
  exact Realizable.of_graph G hc (f.trans e)

theorem Realizable.trivial (A : Type*) [AddCommGroup A] [Subsingleton A] : Realizable A := by
  have hc : (⊤ : SimpleGraph Unit).Connected := SimpleGraph.connected_top
  have := jac_subsingleton (⊤ : SimpleGraph Unit) hc (by simp)
  obtain ⟨e⟩ := addEquiv_of_subsingleton (Jac (⊤ : SimpleGraph Unit)) A
  exact Realizable.of_graph _ hc e

section OnePointUnion

variable {V₁ V₂ : Type} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)

/-- The vertex set of the one-point union of `G₁` and `G₂` at `v₁ = v₂`. -/
abbrev WedgeV (v₁ : V₁) (v₂ : V₂) : Type := {p : V₁ × V₂ // p.1 = v₁ ∨ p.2 = v₂}

/-- The one-point union of `G₁` and `G₂` at `v₁ = v₂`. -/
def wedgeGraph : SimpleGraph (WedgeV v₁ v₂) where
  Adj p q := (p.1.2 = v₂ ∧ q.1.2 = v₂ ∧ G₁.Adj p.1.1 q.1.1) ∨
    (p.1.1 = v₁ ∧ q.1.1 = v₁ ∧ G₂.Adj p.1.2 q.1.2)
  symm := ⟨by
    rintro p q (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr ⟨h2, h1, h3.symm⟩⟩
  loopless := ⟨by
    rintro p (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact G₁.loopless.irrefl _ h
    · exact G₂.loopless.irrefl _ h⟩

/-- The inclusion of `G₁`. -/
def wedgeInl : G₁ →g wedgeGraph G₁ G₂ v₁ v₂ where
  toFun a := ⟨(a, v₂), Or.inr rfl⟩
  map_rel' h := Or.inl ⟨rfl, rfl, h⟩

/-- The inclusion of `G₂`. -/
def wedgeInr : G₂ →g wedgeGraph G₁ G₂ v₁ v₂ where
  toFun b := ⟨(v₁, b), Or.inl rfl⟩
  map_rel' h := Or.inr ⟨rfl, rfl, h⟩

theorem wedgeGraph_connected (h₁ : G₁.Connected) (h₂ : G₂.Connected) :
    (wedgeGraph G₁ G₂ v₁ v₂).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨(v₁, v₂), Or.inl rfl⟩, ?_⟩
  rintro ⟨⟨a, b⟩, hab⟩
  rcases hab with h | h
  · obtain rfl : a = v₁ := h
    exact (h₂.preconnected v₂ b).map (wedgeInr G₁ G₂ a v₂)
  · obtain rfl : b = v₂ := h
    exact (h₁.preconnected v₁ a).map (wedgeInl G₁ G₂ v₁ b)

/-- The first summand of the one-point union. -/
def wedgeIso₁ : G₁ ≃g (wedgeGraph G₁ G₂ v₁ v₂).induce {p | p.1.2 = v₂} where
  toFun a := ⟨⟨(a, v₂), Or.inr rfl⟩, rfl⟩
  invFun s := s.1.1.1
  left_inv a := rfl
  right_inv := by
    rintro ⟨⟨⟨a, b⟩, h⟩, hb⟩
    have hb' : b = v₂ := hb
    subst hb'
    rfl
  map_rel_iff' := by
    intro a b
    constructor
    · rintro (⟨-, -, h⟩ | ⟨-, -, h⟩)
      · exact h
      · exact absurd h (G₂.loopless.irrefl _)
    · intro h
      exact Or.inl ⟨rfl, rfl, h⟩

/-- The second summand of the one-point union. -/
def wedgeIso₂ : G₂ ≃g (wedgeGraph G₁ G₂ v₁ v₂).induce {p | p.1.1 = v₁} where
  toFun b := ⟨⟨(v₁, b), Or.inl rfl⟩, rfl⟩
  invFun s := s.1.1.2
  left_inv b := rfl
  right_inv := by
    rintro ⟨⟨⟨a, b⟩, h⟩, ha⟩
    have ha' : a = v₁ := ha
    subst ha'
    rfl
  map_rel_iff' := by
    intro a b
    constructor
    · rintro (⟨-, -, h⟩ | ⟨-, -, h⟩)
      · exact absurd h (G₁.loopless.irrefl _)
      · exact h
    · intro h
      exact Or.inr ⟨rfl, rfl, h⟩

end OnePointUnion

theorem Realizable.prod {A B : Type*} [AddCommGroup A] [AddCommGroup B] :
    Realizable A → Realizable B → Realizable (A × B) := by
  classical
  rintro ⟨V₁, _, G₁, hc₁, ⟨e₁⟩⟩ ⟨V₂, _, G₂, hc₂, ⟨e₂⟩⟩
  obtain ⟨v₁⟩ := hc₁.nonempty
  obtain ⟨v₂⟩ := hc₂.nonempty
  have : Fintype (WedgeV v₁ v₂) := Fintype.ofFinite _
  have : Fintype ({p | p.1.2 = v₂} : Set (WedgeV v₁ v₂)) := Fintype.ofFinite _
  have : Fintype ({p | p.1.1 = v₁} : Set (WedgeV v₁ v₂)) := Fintype.ofFinite _
  have hcov : ({p | p.1.2 = v₂} : Set (WedgeV v₁ v₂)) ∪ {p | p.1.1 = v₁} = Set.univ :=
    Set.eq_univ_of_forall fun p => p.2.symm
  have hint : ({p | p.1.2 = v₂} : Set (WedgeV v₁ v₂)) ∩ {p | p.1.1 = v₁}
      = {⟨(v₁, v₂), Or.inl rfl⟩} := by
    ext ⟨⟨a, b⟩, h⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.mk.injEq,
      Prod.mk.injEq]
    tauto
  have hno : ∀ x ∈ ({p | p.1.2 = v₂} : Set (WedgeV v₁ v₂)), ∀ y ∈ ({p | p.1.1 = v₁} :
      Set (WedgeV v₁ v₂)), (wedgeGraph G₁ G₂ v₁ v₂).Adj x y →
      x = ⟨(v₁, v₂), Or.inl rfl⟩ ∨ y = ⟨(v₁, v₂), Or.inl rfl⟩ := by
    rintro ⟨⟨a, b⟩, h⟩ hx ⟨⟨c, d⟩, h'⟩ hy (⟨-, hd, -⟩ | ⟨ha, -, -⟩)
    · exact Or.inr (Subtype.ext (Prod.ext hy hd))
    · exact Or.inl (Subtype.ext (Prod.ext ha hx))
  obtain ⟨e⟩ := jac_wedge (wedgeGraph G₁ G₂ v₁ v₂) ⟨(v₁, v₂), Or.inl rfl⟩ {p | p.1.2 = v₂}
    {p | p.1.1 = v₁} rfl rfl hcov hint hno
  exact Realizable.of_graph (wedgeGraph G₁ G₂ v₁ v₂) (wedgeGraph_connected G₁ G₂ v₁ v₂ hc₁ hc₂)
    (e.trans (((Jac.congr (wedgeIso₁ G₁ G₂ v₁ v₂)).symm.trans e₁).prodCongr
      ((Jac.congr (wedgeIso₂ G₁ G₂ v₁ v₂)).symm.trans e₂)))

end Jac8

#print axioms Jac8.jac_wedge
#print axioms Jac8.jac_subsingleton
#print axioms Jac8.cut_vertex_split
#print axioms Jac8.profile_induction
#print axioms Jac8.Realizable.prod
#print axioms Jac8.Realizable.trivial
#print axioms Jac8.grp_prod
