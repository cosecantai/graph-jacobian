/-
  Lemma 2.1 (the Jacobian of a connected graph is the product of the Jacobians of its blocks)
  and the reduction of Theorem 1.1 to the classification of the 2-connected graphs.
-/
import Jac8.BlocksDefs
import Jac8.Wedge

universe u

namespace Jac8

/-! ### (A) Sets versus induced subgraphs -/

section Bridge

variable {V : Type u} {G : SimpleGraph V}

theorem card_eq_ncard (S : Set V) (inst : Fintype S) : @Fintype.card S inst = S.ncard := by
  rw [Fintype.card_eq_nat_card]
  rfl

/-- A walk of the induced graph is a walk of `G` inside the set. -/
theorem walk_of_induce {S : Set V} {x y : S} (p : (G.induce S).Walk x y) :
    ∃ q : G.Walk x.1 y.1, ∀ z ∈ q.support, ∃ h : z ∈ S, (⟨z, h⟩ : S) ∈ p.support := by
  have hq : ∀ z ∈ (p.map (SimpleGraph.Embedding.induce S).toHom).support,
      ∃ h : z ∈ S, (⟨z, h⟩ : S) ∈ p.support := by
    intro z hz
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact ⟨a.2, ha⟩
  exact ⟨p.map (SimpleGraph.Embedding.induce S).toHom, hq⟩

theorem connOn_iff {S : Set V} : ConnOn G S ↔ (G.induce S).Preconnected := by
  constructor
  · intro h x y
    obtain ⟨p, hp⟩ := h x.1 x.2 y.1 y.2
    exact (p.induce S hp).reachable
  · intro h x hx y hy
    obtain ⟨p⟩ := h ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨q, hq⟩ := walk_of_induce p
    exact ⟨q, fun z hz => (hq z hz).fst⟩

theorem connected_induce_iff {S : Set V} :
    (G.induce S).Connected ↔ S.Nonempty ∧ ConnOn G S := by
  rw [SimpleGraph.connected_iff, connOn_iff, and_comm, Set.nonempty_coe_sort]

theorem connOn_of_subsingleton {S : Set V} (h : S.Subsingleton) : ConnOn G S := by
  intro x hx y hy
  obtain rfl := h hx hy
  refine ⟨.nil, fun z hz => ?_⟩
  rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
  exact hz ▸ hx

theorem exists_third {S : Set V} (h : 3 ≤ S.ncard) (x y : V) : ∃ c ∈ S, c ≠ x ∧ c ≠ y := by
  by_contra hcon
  push Not at hcon
  have hsub : S ⊆ {x, y} := fun c hc => by
    by_cases hcx : c = x
    · exact Or.inl hcx
    · exact Or.inr (hcon c hc hcx)
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : ({x, y} : Set V).ncard ≤ 2 :=
    (Set.ncard_insert_le x {y}).trans (by rw [Set.ncard_singleton])
  omega

theorem connOn_diff_of_twoConn {S : Set V} (inst : Fintype S)
    (h : @TwoConn S inst (G.induce S)) (c : V) (hc : c ∈ S) : ConnOn G (S \ {c}) := by
  intro x hx y hy
  obtain ⟨p, hp⟩ := h.2 ⟨c, hc⟩ ⟨x, hx.1⟩ ⟨y, hy.1⟩ (fun e => hx.2 (congrArg Subtype.val e))
    (fun e => hy.2 (congrArg Subtype.val e))
  obtain ⟨q, hq⟩ := walk_of_induce p
  refine ⟨q, fun z hz => ?_⟩
  obtain ⟨hzS, hz'⟩ := hq z hz
  refine ⟨hzS, ?_⟩
  intro hzc
  have hzc' : z = c := hzc
  subst hzc'
  exact hp hz'

/-- A set inducing a 2-connected graph has no cut vertex. -/
theorem noCut_of_twoConn {S : Set V} (inst : Fintype S) (h : @TwoConn S inst (G.induce S)) :
    NoCut G S := by
  have h3 : 3 ≤ S.ncard := by rw [← card_eq_ncard S inst]; exact h.1
  have hd : ∀ c, c ∈ S → ConnOn G (S \ {c}) := fun c hc => connOn_diff_of_twoConn inst h c hc
  have hconn : ConnOn G S := by
    intro x hx y hy
    obtain ⟨c, hc, hcx, hcy⟩ := exists_third h3 x y
    obtain ⟨p, hp⟩ := hd c hc x ⟨hx, fun e => hcx (Eq.symm e)⟩ y ⟨hy, fun e => hcy (Eq.symm e)⟩
    exact ⟨p, fun z hz => (hp z hz).1⟩
  have : Finite S := Finite.of_fintype S
  refine ⟨Set.one_lt_ncard_iff_nontrivial.1 (by omega), hconn, fun c => ?_⟩
  by_cases hc : c ∈ S
  · exact hd c hc
  · rwa [Set.sdiff_singleton_eq_self hc]

/-- A set with at least three elements and without a cut vertex induces a 2-connected graph. -/
theorem twoConn_of_noCut {S : Set V} (inst : Fintype S) (h : NoCut G S) (h3 : 3 ≤ S.ncard) :
    @TwoConn S inst (G.induce S) := by
  refine ⟨by rw [card_eq_ncard S inst]; exact h3, fun v x y hx hy => ?_⟩
  obtain ⟨p, hp⟩ := h.2.2 v.1 x.1 ⟨x.2, fun e => hx (Subtype.ext e)⟩ y.1
    ⟨y.2, fun e => hy (Subtype.ext e)⟩
  refine ⟨p.induce S (fun z hz => (hp z hz).1), ?_⟩
  rw [SimpleGraph.Walk.support_induce, List.mem_attachWith]
  intro hv
  exact (hp v.1 hv).2 rfl

theorem adj_of_connOn_pair {a b : V} (hab : a ≠ b) (h : ConnOn G {a, b}) : G.Adj a b := by
  obtain ⟨p, hp⟩ := h a (Or.inl rfl) b (Or.inr rfl)
  obtain ⟨z, haz, q, rfl⟩ := p.exists_eq_cons_of_ne hab
  have hz : z ∈ ({a, b} : Set V) := hp z (by simp)
  rcases hz with hz | hz
  · subst hz
    exact absurd haz (G.loopless.irrefl _)
  · have hz' : z = b := hz
    subst hz'
    exact haz

/-- A set with two elements inducing a connected graph has no cut vertex. -/
theorem noCut_of_ncard_two {S : Set V} (h2 : S.ncard = 2) (hc : ConnOn G S) : NoCut G S := by
  obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.1 h2
  refine ⟨⟨a, Or.inl rfl, b, Or.inr rfl, hab⟩, hc, fun c => ?_⟩
  by_cases hcS : c ∈ ({a, b} : Set V)
  · apply connOn_of_subsingleton
    have key : ∀ x ∈ ({a, b} : Set V) \ {c}, ∀ y ∈ ({a, b} : Set V) \ {c}, x = y := by
      intro x hx y hy
      have hxc : x ≠ c := hx.2
      have hyc : y ≠ c := hy.2
      have hx1 : x = a ∨ x = b := hx.1
      have hy1 : y = a ∨ y = b := hy.1
      have hc1 : c = a ∨ c = b := hcS
      rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl <;> rcases hc1 with rfl | rfl <;>
        first | rfl | exact absurd rfl hxc | exact absurd rfl hyc
    exact fun x hx y hy => key x hx y hy
  · rwa [Set.sdiff_singleton_eq_self hcS]

/-- A two-element set without cut vertex induces `K₂`. -/
theorem induce_iso_top_two {S : Set V} (h : NoCut G S) (h2 : S.ncard = 2) :
    Nonempty (G.induce S ≃g (⊤ : SimpleGraph (Fin 2))) := by
  obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.1 h2
  have hadj := adj_of_connOn_pair hab h.2.1
  have htop : G.induce ({a, b} : Set V) = ⊤ := by
    ext x y
    rw [SimpleGraph.induce_adj, SimpleGraph.top_adj]
    constructor
    · intro hxy e
      exact G.loopless.irrefl _ (e ▸ hxy)
    · intro hne
      have hx : x.1 = a ∨ x.1 = b := x.2
      have hy : y.1 = a ∨ y.1 = b := y.2
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact absurd (Subtype.ext (hx.trans hy.symm)) hne
      · rw [hx, hy]; exact hadj
      · rw [hx, hy]; exact hadj.symm
      · exact absurd (Subtype.ext (hx.trans hy.symm)) hne
  have e : ({a, b} : Set V) ≃ Fin 2 := Finite.equivFinOfCardEq h2
  rw [htop]
  exact ⟨SimpleGraph.Iso.completeGraph e⟩

theorem ncard_of_iso_top_two {S : Set V} (e : G.induce S ≃g (⊤ : SimpleGraph (Fin 2))) :
    S.ncard = 2 := by
  have := Nat.card_congr e.toEquiv
  rw [Nat.card_fin] at this
  exact this

/-- Iterated induced subgraphs. -/
def induceImageIso (G : SimpleGraph V) (S : Set V) (T : Set S) :
    (G.induce S).induce T ≃g G.induce (Subtype.val '' T) where
  toFun x := ⟨x.1.1, x.1, x.2, rfl⟩
  invFun y := ⟨⟨y.1, by obtain ⟨a, -, h⟩ := y.2; exact h ▸ a.2⟩, by
    obtain ⟨a, ha, h⟩ := y.2
    exact (show a = ⟨y.1, _⟩ from Subtype.ext h) ▸ ha⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Bridge

/-! ### (B) Blocks relative to a set, and their behaviour under a split -/

section BlockIn

variable {V : Type u} {G : SimpleGraph V}

/-- `T` is a block of the subgraph of `G` induced on `S`. -/
def BlockIn (G : SimpleGraph V) (S T : Set V) : Prop :=
  T ⊆ S ∧ NoCut G T ∧ ∀ T' : Set V, T ⊆ T' → T' ⊆ S → NoCut G T' → T' = T

theorem blockIn_univ_iff (T : Set V) : BlockIn G Set.univ T ↔ IsBlock G T := by
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, fun T' hT hn => h2 T' hT (Set.subset_univ _) hn⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Set.subset_univ _, h1, fun T' hT _ hn => h2 T' hT hn⟩

theorem blockIn_self_iff {S : Set V} (hS : NoCut G S) (T : Set V) : BlockIn G S T ↔ T = S := by
  constructor
  · rintro ⟨h0, -, h2⟩
    exact (h2 S h0 subset_rfl hS).symm
  · rintro rfl
    exact ⟨subset_rfl, hS, fun T' h1 h2 _ => Set.Subset.antisymm h2 h1⟩

/-- A set without cut vertex lies on one side of a split. -/
theorem noCut_subset_side {A₁ A₂ T : Set V} {v : V} (hv1 : v ∈ A₁) (hv2 : v ∈ A₂)
    (hno : ∀ x ∈ A₁, ∀ y ∈ A₂, G.Adj x y → x = v ∨ y = v)
    (hT : NoCut G T) (hsub : T ⊆ A₁ ∪ A₂) : T ⊆ A₁ ∨ T ⊆ A₂ := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨a, haT, ha1⟩ := Set.not_subset.1 h1
  obtain ⟨b, hbT, hb2⟩ := Set.not_subset.1 h2
  have hb1 : b ∈ A₁ := (hsub hbT).resolve_right hb2
  have hav : a ≠ v := fun e => ha1 (e ▸ hv1)
  have hbv : b ≠ v := fun e => hb2 (e ▸ hv2)
  obtain ⟨p, hp⟩ := hT.2.2 v b ⟨hbT, hbv⟩ a ⟨haT, hav⟩
  obtain ⟨d, hd, hd1, hd2⟩ := p.exists_boundary_dart A₁ hb1 ha1
  have hf := hp _ (p.dart_fst_mem_support_of_mem_darts hd)
  have hs := hp _ (p.dart_snd_mem_support_of_mem_darts hd)
  have hs2 : d.snd ∈ A₂ := (hsub hs.1).resolve_left hd2
  rcases hno _ hd1 _ hs2 d.adj with h | h
  · exact hf.2 h
  · exact hs.2 h

theorem blockIn_of_side {A₁ A₂ T : Set V} {v : V} (hv1 : v ∈ A₁) (hv2 : v ∈ A₂)
    (hint : ∀ x, x ∈ A₁ → x ∈ A₂ → x = v)
    (hno : ∀ x ∈ A₁, ∀ y ∈ A₂, G.Adj x y → x = v ∨ y = v)
    (h : BlockIn G A₁ T) : BlockIn G (A₁ ∪ A₂) T := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0.trans Set.subset_union_left, h1, fun T' hTT' hT' hn => ?_⟩
  rcases noCut_subset_side hv1 hv2 hno hn hT' with hs | hs
  · exact h2 T' hTT' hs hn
  · exfalso
    apply Set.not_subsingleton_iff.2 h1.1
    intro x hx y hy
    rw [hint x (h0 hx) (hs (hTT' hx)), hint y (h0 hy) (hs (hTT' hy))]

theorem blockIn_split {S A₁ A₂ : Set V} {v : V} (hv1 : v ∈ A₁) (hv2 : v ∈ A₂)
    (hS : S = A₁ ∪ A₂) (hint : ∀ x, x ∈ A₁ → x ∈ A₂ → x = v)
    (hno : ∀ x ∈ A₁, ∀ y ∈ A₂, G.Adj x y → x = v ∨ y = v) (T : Set V) :
    BlockIn G S T ↔ BlockIn G A₁ T ∨ BlockIn G A₂ T := by
  subst hS
  constructor
  · rintro ⟨h0, h1, h2⟩
    rcases noCut_subset_side hv1 hv2 hno h1 h0 with hs | hs
    · exact Or.inl ⟨hs, h1, fun T' hTT' hT' hn =>
        h2 T' hTT' (hT'.trans Set.subset_union_left) hn⟩
    · exact Or.inr ⟨hs, h1, fun T' hTT' hT' hn =>
        h2 T' hTT' (hT'.trans Set.subset_union_right) hn⟩
  · rintro (h | h)
    · exact blockIn_of_side hv1 hv2 hint hno h
    · rw [Set.union_comm]
      exact blockIn_of_side hv2 hv1 (fun x hx2 hx1 => hint x hx1 hx2)
        (fun x hx y hy hxy => (hno y hy x hx hxy.symm).symm) h

theorem blockIn_disjoint {A₁ A₂ : Set V} {v : V}
    (hint : ∀ x, x ∈ A₁ → x ∈ A₂ → x = v) (T : Set V)
    (h1 : BlockIn G A₁ T) (h2 : BlockIn G A₂ T) : False := by
  apply Set.not_subsingleton_iff.2 h1.2.1.1
  intro x hx y hy
  rw [hint x (h1.1 hx) (h2.1 hx), hint y (h1.1 hy) (h2.1 hy)]

end BlockIn

/-! ### Products indexed by subtypes -/

theorem pi_split {ι : Type*} (M : ι → Type*) [∀ i, AddCommGroup (M i)] (p q r : ι → Prop)
    (h : ∀ i, r i ↔ (p i ∨ q i)) (hd : ∀ i, p i → q i → False) :
    Nonempty ((((i : {i // p i}) → M i.1) × ((i : {i // q i}) → M i.1)) ≃+
      ((i : {i // r i}) → M i.1)) := by
  classical
  refine ⟨{
    toFun := fun fg i => if hp : p i.1 then fg.1 ⟨i.1, hp⟩
      else fg.2 ⟨i.1, ((h i.1).1 i.2).resolve_left hp⟩
    invFun := fun F => (fun i => F ⟨i.1, (h i.1).2 (Or.inl i.2)⟩,
      fun i => F ⟨i.1, (h i.1).2 (Or.inr i.2)⟩)
    left_inv := ?_
    right_inv := ?_
    map_add' := ?_ }⟩
  · rintro ⟨f, g⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · dsimp only
      split_ifs with hp
      · rfl
      · exact absurd i.2 hp
    · dsimp only
      split_ifs with hp
      · exact (hd _ hp i.2).elim
      · rfl
  · intro F
    funext i
    dsimp only
    split_ifs <;> rfl
  · rintro ⟨f, g⟩ ⟨f', g'⟩
    funext i
    simp only [Prod.mk_add_mk, Pi.add_apply]
    split_ifs <;> rfl

theorem pi_congr_prop {ι : Type*} (M : ι → Type*) [∀ i, AddCommGroup (M i)] (p q : ι → Prop)
    (h : ∀ i, p i ↔ q i) :
    Nonempty (((i : {i // p i}) → M i.1) ≃+ ((i : {i // q i}) → M i.1)) := by
  obtain rfl : p = q := funext fun i => propext (h i)
  exact ⟨AddEquiv.refl _⟩

/-! ### (C) The block decomposition -/

/-- Splitting the subgraph induced on `S` at a cut vertex, inside `V`. -/
theorem split_in {V : Type u} [Fintype V] (G : SimpleGraph V) (S : Set V)
    (hc : (G.induce S).Connected) (h3 : 3 ≤ S.ncard)
    (hn : ¬ @TwoConn S (Fintype.ofFinite S) (G.induce S)) :
    ∃ (v : V) (A₁ A₂ : Set V), v ∈ A₁ ∧ v ∈ A₂ ∧ S = A₁ ∪ A₂ ∧
      (∀ x, x ∈ A₁ → x ∈ A₂ → x = v) ∧
      (∀ x ∈ A₁, ∀ y ∈ A₂, G.Adj x y → x = v ∨ y = v) ∧
      A₁.ncard < S.ncard ∧ A₂.ncard < S.ncard ∧
      (G.induce A₁).Connected ∧ (G.induce A₂).Connected ∧
      Nonempty (JacOn G S ≃+ JacOn G A₁ × JacOn G A₂) := by
  classical
  let inst : Fintype S := Fintype.ofFinite S
  obtain ⟨v, S₁, S₂, hv1, hv2, hcov, hint, hno, hc1, hc2, hcon1, hcon2⟩ :=
    cut_vertex_split (G.induce S) hc (by rw [card_eq_ncard]; exact h3) hn
  have hm : ∀ x : S, x ∈ S₁ ∨ x ∈ S₂ := fun x => by
    have h := Finset.mem_univ x
    rw [← hcov] at h
    exact (@Finset.mem_union _ (fun a b => Classical.propDecidable (a = b)) _ _ _).1 h
  have hb : ∀ x : S, x ∈ S₁ → x ∈ S₂ → x = v := fun x h1 h2 =>
    Finset.mem_singleton.1 ((Finset.ext_iff.1 hint x).1
      ((@Finset.mem_inter _ (fun a b => Classical.propDecidable (a = b)) _ _ _).2 ⟨h1, h2⟩))
  have hcov' : (S₁ : Set S) ∪ (S₂ : Set S) = Set.univ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => hm x⟩
  have hint' : (S₁ : Set S) ∩ (S₂ : Set S) = {v} := by
    ext x
    constructor
    · intro h
      exact hb x h.1 h.2
    · intro h
      rw [Set.mem_singleton_iff] at h
      subst h
      exact ⟨hv1, hv2⟩
  refine ⟨v.1, Subtype.val '' (S₁ : Set S), Subtype.val '' (S₂ : Set S), ⟨v, hv1, rfl⟩,
    ⟨v, hv2, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Set.image_union, hcov', Set.image_univ, Subtype.range_coe]
  · rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hba : b = a := Subtype.ext hab
    subst hba
    have hmem : b ∈ (S₁ : Set S) ∩ (S₂ : Set S) := ⟨ha, hb⟩
    rw [hint'] at hmem
    exact congrArg Subtype.val hmem
  · rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ hadj
    rcases hno a ha b hb hadj with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  · rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
      ← card_eq_ncard S _]
    exact hc1
  · rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
      ← card_eq_ncard S _]
    exact hc2
  · exact (induceImageIso G S (S₁ : Set S)).connected_iff.1 hcon1
  · exact (induceImageIso G S (S₂ : Set S)).connected_iff.1 hcon2
  · obtain ⟨e⟩ := jac_wedge (G.induce S) v (S₁ : Set S) (S₂ : Set S) hv1 hv2 hcov' hint'
      (fun x hx y hy => hno x hx y hy)
    exact ⟨e.trans
      ((@Jac.congr _ _ _ (Fintype.ofFinite _) _ _ (induceImageIso G S (S₁ : Set S))).prodCongr
        (@Jac.congr _ _ _ (Fintype.ofFinite _) _ _ (induceImageIso G S (S₂ : Set S))))⟩

/-- Lemma 2.1 for the subgraph induced on a set `S`. -/
theorem jac_blocksIn {V : Type u} [Fintype V] (G : SimpleGraph V) :
    ∀ n : ℕ, ∀ S : Set V, S.ncard = n → (G.induce S).Connected →
      Nonempty (JacOn G S ≃+ ((T : {T : Set V // BlockIn G S T}) → JacOn G T.1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hc
    have hconn : ConnOn G S := (connected_induce_iff.1 hc).2
    by_cases hnc : NoCut G S
    · have hiff := blockIn_self_iff hnc
      let _ : Unique {T : Set V // BlockIn G S T} :=
        ⟨⟨⟨S, (hiff S).2 rfl⟩⟩, fun T => Subtype.ext ((hiff T.1).1 T.2)⟩
      exact ⟨(AddEquiv.piUnique (fun T : {T : Set V // BlockIn G S T} => JacOn G T.1)).symm⟩
    · by_cases h2 : S.ncard ≤ 2
      · have h1 : ¬ S.Nontrivial := by
          intro hnt
          have : 1 < S.ncard := Set.one_lt_ncard_iff_nontrivial.2 hnt
          exact hnc (noCut_of_ncard_two (by omega) hconn)
        have : IsEmpty {T : Set V // BlockIn G S T} :=
          ⟨fun T => h1 (T.2.2.1.1.mono T.2.1)⟩
        have : Subsingleton (JacOn G S) :=
          @jac_subsingleton S (Fintype.ofFinite S) (G.induce S) hc
            (by rw [card_eq_ncard]; exact h2)
        exact addEquiv_of_subsingleton _ _
      · have htc : ¬ @TwoConn S (Fintype.ofFinite S) (G.induce S) :=
          fun h => hnc (noCut_of_twoConn _ h)
        obtain ⟨v, A₁, A₂, hv1, hv2, hS, hint, hno, hc1, hc2, hcon1, hcon2, ⟨e⟩⟩ :=
          split_in G S hc (by omega) htc
        obtain ⟨e₁⟩ := ih _ (hn ▸ hc1) A₁ rfl hcon1
        obtain ⟨e₂⟩ := ih _ (hn ▸ hc2) A₂ rfl hcon2
        obtain ⟨f⟩ := pi_split (fun T : Set V => JacOn G T) (BlockIn G A₁) (BlockIn G A₂)
          (BlockIn G S) (fun T => blockIn_split hv1 hv2 hS hint hno T)
          (fun T => blockIn_disjoint hint T)
        exact ⟨(e.trans (e₁.prodCongr e₂)).trans f⟩

/-- Lemma 2.1: the Jacobian of a connected graph is the product of the Jacobians of its blocks. -/
theorem jac_blocks {V : Type u} [Fintype V] (G : SimpleGraph V) (hc : G.Connected) :
    Nonempty (Jac G ≃+ ((S : {S : Set V // IsBlock G S}) → JacOn G S.1)) := by
  have hc' : (G.induce Set.univ).Connected := (SimpleGraph.induceUnivIso G).connected_iff.2 hc
  obtain ⟨e⟩ := jac_blocksIn G _ Set.univ rfl hc'
  obtain ⟨f⟩ := pi_congr_prop (fun T : Set V => JacOn G T) (BlockIn G Set.univ) (IsBlock G)
    blockIn_univ_iff
  exact ⟨((@Jac.congr _ (Fintype.ofFinite _) _ _ _ _
    (SimpleGraph.induceUnivIso G)).symm.trans e).trans f⟩

/-! ### (D) Theorem 1.1 from the classification of the 2-connected graphs -/

theorem block_killed_iff {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hcl : ∀ {W : Type u} [Fintype W] (B : SimpleGraph W), TwoConn B → (Killed8 B ↔ InList B))
    {S : Set V} (hS : IsBlock G S) :
    (∀ x : JacOn G S, (8 : ℕ) • x = 0) ↔
      (Nonempty (G.induce S ≃g (⊤ : SimpleGraph (Fin 2))) ∨ InList (G.induce S)) := by
  have hnc := hS.1
  have h2 : 1 < S.ncard := Set.one_lt_ncard_iff_nontrivial.2 hnc.1
  by_cases h : S.ncard = 2
  · have hconn : (G.induce S).Connected := connected_induce_iff.2 ⟨hnc.1.nonempty, hnc.2.1⟩
    have : Subsingleton (JacOn G S) :=
      @jac_subsingleton S (Fintype.ofFinite S) (G.induce S) hconn
        (by rw [card_eq_ncard]; omega)
    exact ⟨fun _ => Or.inl (induce_iso_top_two hnc h), fun _ x => Subsingleton.elim _ _⟩
  · have htc : @TwoConn S (Fintype.ofFinite S) (G.induce S) :=
      twoConn_of_noCut _ hnc (by omega)
    have hk := @hcl S (Fintype.ofFinite S) (G.induce S) htc
    constructor
    · intro hx
      exact Or.inr (hk.1 hx)
    · rintro (⟨⟨e⟩⟩ | hl)
      · exact absurd (ncard_of_iso_top_two e) h
      · exact hk.2 hl

/-- Theorem 1.1, given the classification of the 2-connected graphs. -/
theorem killed8_iff_blocks {V : Type u} [Fintype V] (G : SimpleGraph V) (hc : G.Connected)
    (hcl : ∀ {W : Type u} [Fintype W] (B : SimpleGraph W), TwoConn B → (Killed8 B ↔ InList B)) :
    Killed8 G ↔ ∀ S : Set V, IsBlock G S →
      (Nonempty (G.induce S ≃g (⊤ : SimpleGraph (Fin 2))) ∨ InList (G.induce S)) := by
  classical
  obtain ⟨e⟩ := jac_blocks G hc
  have h1 : Killed8 G ↔
      ∀ S : {S : Set V // IsBlock G S}, ∀ x : JacOn G S.1, (8 : ℕ) • x = 0 := by
    constructor
    · intro hk S x
      have h2 := congrArg e (hk (e.symm (Pi.single S x)))
      rw [map_nsmul, e.apply_symm_apply, map_zero] at h2
      have h3 := congrFun h2 S
      simpa using h3
    · intro h
      exact Killed8.of_equiv e (fun a => funext fun S => h S (a S))
  rw [h1]
  constructor
  · intro h S hS
    exact (block_killed_iff G hcl hS).1 (h ⟨S, hS⟩)
  · intro h S
    exact (block_killed_iff G hcl S.2).2 (h S.1 S.2)

end Jac8

#print axioms Jac8.jac_blocks
#print axioms Jac8.killed8_iff_blocks
