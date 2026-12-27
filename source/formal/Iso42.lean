import Sharp42

/-! # Matching realizations by a bijection on their actual sets of vertices

An isomorphism is a function whose restriction is a bijection on the vertex sets
and carries the whole edge set onto the target edge set. No condition is placed on
the values of the function off the finite vertex set.
-/
open Finset
open scoped Classical
noncomputable section
namespace Four

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : Edges α} {F : Edges β} {S X : Finset α} {T Y : Finset β}
  {r w : α} {s v : β} {k : Kind} {ks : List Kind}

def Isomorphic (E : Edges α) (S : Finset α) (F : Edges β) (T : Finset β) :=
  ∃ f : α → β, S.image f = T ∧ Set.InjOn f ↑S ∧ E.image (Finset.image f) = F

theorem Atom.spoke_form (a : Atom E r X k) (h : Star E X w) :
    E = spokes r (nb E X r) ∪ spokes w (X.erase w) := by
  ext t
  constructor
  · intro he
    obtain ⟨x,hix,y,hiy,n,rfl⟩ := a.graph t he
    rcases mem_insert.mp hix with rfl|hx
    · exact mem_union_left _ (spoke_adj.mpr (mem_nb.mpr ⟨(mem_insert.mp hiy).resolve_left n.symm,he⟩))
    rcases mem_insert.mp hiy with rfl|hy
    · exact mem_union_left _ (adj.flip (spoke_adj.mpr (mem_nb.mpr ⟨hx,adj.flip he⟩)))
    apply mem_union_right
    by_cases i : x = w
    · subst x
      exact spoke_adj.mpr (mem_erase.mpr ⟨n.symm,hy⟩)
    have j : y = w := by
      by_contra j
      exact h.2.2 x hx i y hy j n he
    subst y
    exact adj.flip (spoke_adj.mpr (mem_erase.mpr ⟨i,hx⟩))
  · intro he
    rcases mem_union.mp he with t|t
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp t
      exact (mem_nb.mp hz).2
    obtain ⟨z,hz,rfl⟩ := mem_image.mp t
    exact h.2.1 z (mem_erase.mp hz).2 (mem_erase.mp hz).1

theorem image_spokes (f : α → β) (r : α) (X : Finset α) :
    (spokes r X).image (Finset.image f) = spokes (f r) (X.image f) := by
  simp only [spokes,image_image,Function.comp_def,image_insert,image_singleton]

theorem marked_map (c : X.card = Y.card) (hw : w ∈ X) (hv : v ∈ Y)
    (rX : r ∉ X) (s : β) :
    ∃ f : α → β, f r = s ∧ f w = v ∧ X.image f = Y ∧ (X.erase w).image f = Y.erase v := by
  let e := Finset.equivOfCardEq c
  let σ := e.trans (Equiv.swap (e ⟨w,hw⟩) ⟨v,hv⟩)
  have p : σ ⟨w,hw⟩ = ⟨v,hv⟩ := by simp [σ]
  let f : α → β := fun x ↦ if hx : x ∈ X then (σ ⟨x,hx⟩).val else s
  have h (x : α) (hx : x ∈ X) : f x = (σ ⟨x,hx⟩).val := dif_pos hx
  have a : f w = v := by rw [h w hw,p]
  have b : X.image f = Y := by
    ext y
    constructor
    · intro i
      obtain ⟨x,hx,rfl⟩ := mem_image.mp i
      rw [h x hx]
      exact (σ ⟨x,hx⟩).property
    intro hy
    obtain ⟨⟨x,hx⟩,z⟩ := σ.surjective ⟨y,hy⟩
    exact mem_image.mpr ⟨x,hx,by rw [h x hx,z]⟩
  have inj : Set.InjOn f ↑X := card_image_iff.mp (by rw [b,c])
  refine ⟨f,dif_neg rX,a,b,?_⟩
  ext y
  rw [mem_erase, ← b, ← a]
  constructor
  · intro i
    obtain ⟨x,hx,rfl⟩ := mem_image.mp i
    obtain ⟨n,t⟩ := mem_erase.mp hx
    exact ⟨fun u ↦ n (inj t hw u),mem_image_of_mem f t⟩
  rintro ⟨n,t⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp t
  exact mem_image_of_mem f (mem_erase.mpr ⟨fun u ↦ n (congrArg f u),hx⟩)

theorem Atom.matching (a : Atom E r X k) (b : Atom F s Y k) :
    ∃ f : α → β, f r = s ∧ X.image f = Y ∧ E.image (Finset.image f) = F := by
  obtain ⟨w,t,p⟩ := a.shape
  obtain ⟨v,u,q⟩ := b.shape
  obtain ⟨f,fr,fw,g,h⟩ := marked_map (a.size.trans b.size.symm) t.1 u.1 a.fresh s
  refine ⟨f,fr,g,?_⟩
  rw [a.spoke_form t,b.spoke_form u,image_union,image_spokes,image_spokes,fr,fw,p,q,h]
  split <;> simp only [g,h]

theorem image_edges_eq {f g : α → β} (a : On E S) (h : Set.EqOn f g ↑S) :
    E.image (Finset.image f) = E.image (Finset.image g) := by
  apply image_congr
  intro e he
  exact image_congr (fun _ hx ↦ h (a.sub he hx))

theorem Pack.matching (a : Pack r E X ks) (b : Pack s F Y ks) :
    ∃ f : α → β, f r = s ∧ X.image f = Y ∧ E.image (Finset.image f) = F := by
  induction a generalizing F Y with
  | nil =>
    cases b
    exact ⟨fun _ ↦ s,rfl,image_empty _,image_empty _⟩
  | @cons L R A B k l a p d ih =>
    cases b with
    | @cons U V C D _ _ b t _ =>
      obtain ⟨f,fr,fA,fL⟩ := a.matching b
      obtain ⟨g,gr,gB,gR⟩ := ih t
      let j : α → β := fun x ↦ if x ∈ A then f x else g x
      have jr : j r = s := by simp [j,a.fresh,gr]
      have i : Set.EqOn j f ↑A := by intro x hx; exact if_pos hx
      have u : Set.EqOn j g ↑B := by
        intro x hx
        exact if_neg (fun h ↦ disjoint_left.mp d h hx)
      have v : Set.EqOn j f ↑(insert r A : Finset α) := by
        intro x hx
        rcases mem_insert.mp hx with rfl|h
        · exact jr.trans fr.symm
        exact i h
      have w : Set.EqOn j g ↑(insert r B : Finset α) := by
        intro x hx
        rcases mem_insert.mp hx with rfl|h
        · exact jr.trans gr.symm
        exact u h
      exact ⟨j,jr,by rw [image_union,image_congr i,image_congr u,fA,gB],
        by rw [image_union,image_edges_eq a.graph v,image_edges_eq p.graph w,fL,gR]⟩

theorem same_model_iso {k : Model} (a : Realizes E S k) (b : Realizes F T k)
    (c : S.card = T.card) : Isomorphic E S F T := by
  obtain ⟨r,hr,p⟩ := a
  obtain ⟨s,hs,q⟩ := b
  rw [c] at p
  obtain ⟨f,fr,g,h⟩ := p.matching q
  have i : S.image f = T := by
    calc S.image f = (insert r (S.erase r)).image f := by rw [insert_erase hr]
         _ = T := by rw [image_insert,g,fr,insert_erase hs]
  exact ⟨f,i,card_image_iff.mp (by rw [i,c]),h⟩

end Four
