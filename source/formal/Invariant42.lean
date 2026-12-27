import Iso42

/-! # Edge counts and existence of a universal vertex are isomorphism invariants -/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : Edges α} {F : Edges β} {S X Y : Finset α} {T : Finset β}
  {r x y : α} {k : Kind} {ks : List Kind} {f : α → β}

def HasHub (E : Edges α) (S : Finset α) :=
  ∃ r ∈ S, ∀ x ∈ S, x ≠ r → adj E r x

omit [DecidableEq α] in
theorem reflect_set (i : Set.InjOn f ↑S) (a : X ⊆ S) (b : Y ⊆ S)
    (eq : X.image f = Y.image f) : X = Y := by
  apply coe_injective
  apply (i.image_eq_image_iff (coe_subset.mpr a) (coe_subset.mpr b)).mp
  rw [← coe_image,← coe_image,eq]

theorem reflect_edge (g : On E S) (i : Set.InjOn f ↑S) (h : E.image (Finset.image f) = F)
    (a : x ∈ S) (b : y ∈ S) : adj E x y ↔ adj F (f x) (f y) := by
  unfold adj
  have c : ({x,y} : Finset α) ⊆ S := by simp [insert_subset_iff,a,b]
  rw [← h,← image_singleton,← image_insert]
  refine ⟨mem_image_of_mem _,fun u ↦ ?_⟩
  obtain ⟨e,he,q⟩ := mem_image.mp u
  exact (reflect_set i (g.sub he) c q) ▸ he

theorem Isomorphic.invariants (h : Isomorphic E S F T) (g : On E S) :
    S.card = T.card ∧ E.card = F.card ∧ (HasHub E S ↔ HasHub F T) := by
  obtain ⟨f,t,i,e⟩ := h
  have j : Set.InjOn (Finset.image f) ↑E :=
    fun _ ha _ hb u ↦ reflect_set i (g.sub ha) (g.sub hb) u
  refine ⟨by rw [← t,card_image_of_injOn i],by rw [← e,card_image_of_injOn j],?_⟩
  rw [← t]
  constructor
  · rintro ⟨r,hr,p⟩
    refine ⟨f r,mem_image_of_mem f hr,?_⟩
    intro z hz n
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (reflect_edge g i e hr hx).mp (p x hx (fun q ↦ n (congrArg f q)))
  rintro ⟨z,hz,p⟩
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
  exact ⟨r,hr,fun x hx n ↦ (reflect_edge g i e hr hx).mpr
    (p (f x) (mem_image_of_mem f hx) (fun q ↦ n (i hx hr q)))⟩

/-- Explicit bijection interface, including distinct ambient types. -/
theorem Isomorphic.bijection (h : Isomorphic E S F T) (g : On E S) :
    ∃ σ : ↥S ≃ ↥T, ∀ x y : S, adj E x y ↔ adj F (σ x) (σ y) := by
  obtain ⟨f,t,i,e⟩ := h
  have b : Set.BijOn f ↑S ↑T := by rw [←t,coe_image]; exact i.bijOn_image
  exact ⟨b.equiv f,fun x y ↦ reflect_edge g i e x.property y.property⟩

theorem spokes_card (r : α) (X : Finset α) : (spokes r X).card = X.card := by
  apply card_image_of_injOn
  intro x _ y _ e
  simpa [pair_inj] using e

theorem Atom.edges (a : Atom E r X k) :
    E.card = (if k = .bipartite then 3 else k.size) + (k.size - 1) := by
  obtain ⟨w,t,_⟩ := a.shape
  have d : Disjoint (spokes r (nb E X r)) (spokes w (X.erase w)) := by
    apply disjoint_left.mpr
    intro e he j
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact a.fresh (edge_info (spokes_on (notMem_erase w X) t.1 (erase_subset w X)) j).1
  rw [a.spoke_form t,card_union_of_disjoint d,spokes_card,spokes_card,a.root_degree,
    card_erase_of_mem t.1,a.size]

theorem Pack.edges (p : Pack r E X ks) :
    E.card = ks.count .leaf + 3 * ks.count .triangle + 5 * ks.count .diamond +
      6 * ks.count .bipartite := by
  induction p with
  | nil => rfl
  | @cons L R A B k l a p d ih =>
    have dis : Disjoint L R := by
      apply disjoint_left.mpr
      intro e u v
      obtain ⟨x,hx,y,hy,n,rfl⟩ := a.graph e u
      obtain ⟨i,j,_⟩ := edge_info p.graph v
      have m := common_root_meet r d
      exact n ((in_meet m hx i).trans (in_meet m hy j).symm)
    rw [card_union_of_disjoint dis,a.edges,ih]
    cases k <;> simp [Kind.size] <;> omega

theorem Realizes.edges {j : Model} (a : Realizes E S j) :
    E.card = S.card + if j = .cactus then 3 else 2 := by
  have v := a.valid
  obtain ⟨r,_,p⟩ := a
  rw [p.edges]
  cases j <;> simp [Model.valid,Model.parts,diamonds,seven,flowers,List.count_replicate] at * <;>
    omega

end Four
