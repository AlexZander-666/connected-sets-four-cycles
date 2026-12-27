import Count42

/-! # Single-root unions: the bijections that give the rooted product and avoiding sum -/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E : Edges α} {A B T X Y S : Finset α} {r x y : α}

def Apart (E : Edges α) (X Y : Finset α) : Prop :=
  Disjoint X Y ∧ ∀ u ∈ X, ∀ v ∈ Y, ¬adj E u v

theorem Apart.symm (h : Apart E X Y) : Apart E Y X :=
  ⟨h.1.symm, fun u hu v hv e ↦ h.2 v hv u hu e.flip⟩

theorem Apart.mono (h : Apart E X Y) (a : A ⊆ X) (b : B ⊆ Y) : Apart E A B :=
  ⟨h.1.mono a b, fun u hu v hv ↦ h.2 u (a hu) v (b hv)⟩

theorem Apart.one_side (h : Apart E X Y) (s : T ⊆ X ∪ Y) (c : Conn E T) :
    T ⊆ X ∨ T ⊆ Y := by
  by_cases p : T ⊆ X
  · exact Or.inl p
  right
  obtain ⟨y,hy,ny⟩ := not_subset.mp p
  intro x hx
  by_contra nx
  have xf := (mem_union.mp (s hx)).resolve_right nx
  obtain ⟨a,ha,b,hb,ax,bx,e⟩ := c.cross (· ∈ X) hx xf hy ny
  exact h.2 _ ax _ ((mem_union.mp (s hb)).resolve_left bx) e

theorem Apart.N_sum (h : Apart E X Y) : N E (X ∪ Y) = N E X + N E Y := by
  have eq : family E (X ∪ Y) = family E X ∪ family E Y := by
    ext t
    simp only [mem_family,mem_union]
    constructor
    · rintro ⟨s,c⟩
      exact (h.one_side s c).imp (fun q ↦ ⟨q,c⟩) (fun q ↦ ⟨q,c⟩)
    · rintro (⟨s,c⟩|⟨s,c⟩)
      · exact ⟨s.trans subset_union_left,c⟩
      · exact ⟨s.trans subset_union_right,c⟩
  have d : Disjoint (family E X) (family E Y) := by
    apply disjoint_left.mpr
    intro t a b
    obtain ⟨x,hx⟩ := (mem_family.mp a).2.1
    exact disjoint_left.mp h.1 ((mem_family.mp a).1 hx) ((mem_family.mp b).1 hx)
  unfold N
  rw [eq,card_union_of_disjoint d]

theorem Join.symm (j : Join E A B r) : Join E B A r :=
  ⟨(inter_comm ..).trans j.1, fun _ a n _ b m e ↦ j.2 _ b m _ a n e.flip⟩

theorem Join.left (j : Join E A B r) : r ∈ A :=
  (mem_inter.mp (show r ∈ A ∩ B by rw [j.1]; simp)).1

theorem Join.right (j : Join E A B r) : r ∈ B := j.symm.left

theorem Join.uniq (j : Join E A B r) (a : x ∈ A) (b : x ∈ B) : x = r := by
  have h := mem_inter.mpr ⟨a,b⟩
  rw [j.1] at h
  exact mem_singleton.mp h

theorem Join.separate (j : Join E A B r) : Apart E (A.erase r) (B.erase r) := by
  simp only [Apart,disjoint_left,mem_erase]
  exact ⟨fun _ a b ↦ a.1 (j.uniq a.2 b.2),fun x a y b ↦ j.2 x a.2 a.1 y b.2 b.1⟩

theorem Apart.join (h : Apart E X Y) (r : α) : Join E (insert r X) (insert r Y) r := by
  constructor
  · ext x
    simp only [mem_inter, mem_insert, mem_singleton]
    have n : x ∈ X → x ∈ Y → False := fun hx ↦ disjoint_left.mp h.1 hx
    tauto
  · intro x hx nx y hy ny
    exact h.2 x ((mem_insert.mp hx).resolve_left nx) y ((mem_insert.mp hy).resolve_left ny)

theorem Join.small (j : Join E A B r) (a : X ⊆ A) (b : Y ⊆ B) (x : r ∈ X) (y : r ∈ Y) :
    Join E X Y r := by
  refine ⟨?_, fun u hu nu v hv nv ↦ j.2 u (a hu) nu v (b hv) nv⟩
  ext z
  simp only [mem_inter,mem_singleton]
  exact ⟨fun p ↦ j.uniq (a p.1) (b p.2), fun h ↦ h ▸ ⟨x,y⟩⟩

theorem Join.connected_left (j : Join E A B r) (c : Conn E (A ∪ B)) : Conn E A := by
  refine conn_of_root j.left ?_
  intro x hx f hf
  let g := fun z ↦ if z ∈ A then f z else f r
  have q : ∀ y ∈ A ∪ B, ∀ z ∈ A ∪ B, adj E y z → g y → g z := by
    intro y hy z hz e
    by_cases a : y ∈ A <;> by_cases b : z ∈ A
    · simpa [g,a,b] using (hf y a z b e).mp
    · have yr : y = r := by
        by_contra ne
        exact j.2 _ a ne _ ((mem_union.mp hz).resolve_left b) (fun h ↦ b (h ▸ j.left)) e
      simp [g,b,yr]
    · have zr : z = r := by
        by_contra ne
        exact j.2 _ b ne _ ((mem_union.mp hy).resolve_left a) (fun h ↦ a (h ▸ j.left)) e.flip
      simp [g,a,zr]
    · simp [g,a,b]
  have fg : Flat E (A ∪ B) g := fun u hu v hv e ↦ ⟨q u hu v hv e,q v hv u hu e.flip⟩
  simpa [g,j.left,hx] using c.2 r (mem_union_left _ j.left) x (mem_union_left _ hx) g fg

theorem cover_inter (s : T ⊆ A ∪ B) : T ∩ A ∪ T ∩ B = T := by
  ext x
  have m : x ∈ T → x ∈ A ∨ x ∈ B := fun h ↦ mem_union.mp (s h)
  simp only [mem_union,mem_inter]
  tauto

theorem Join.trace (j : Join E A B r) (s : T ⊆ A ∪ B) (c : Conn E T) (t : r ∈ T) :
    Conn E (T ∩ A) := by
  have small := j.small (X:=T ∩ A) (Y:=T ∩ B) inter_subset_right inter_subset_right
    (mem_inter.mpr ⟨t,j.left⟩) (mem_inter.mpr ⟨t,j.right⟩)
  exact small.connected_left (by rwa [cover_inter s])

theorem Join.inter_union (j : Join E A B r) (a : X ⊆ A) (b : Y ⊆ B) (x : r ∈ X) :
    (X ∪ Y) ∩ A = X := by
  ext z
  simp only [mem_inter,mem_union]
  refine ⟨fun h ↦ h.1.elim id (fun p ↦ ?_),fun h ↦ ⟨Or.inl h,a h⟩⟩
  rw [j.uniq h.2 (b p)]
  exact x

theorem Join.product (j : Join E A B r) :
    H E (A ∪ B) r = H E A r * H E B r := by
  unfold H
  rw [← card_product]
  refine card_bij' (fun t _ ↦ (t ∩ A,t ∩ B)) (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨s,c,rt⟩ := mem_hit.mp ht
    refine mem_product.mpr ⟨mem_hit.mpr ⟨inter_subset_right,j.trace s c rt,
      mem_inter.mpr ⟨rt,j.left⟩⟩,mem_hit.mpr ⟨inter_subset_right,?_,
      mem_inter.mpr ⟨rt,j.right⟩⟩⟩
    exact j.symm.trace (by rwa [union_comm]) c rt
  · rintro ⟨x,y⟩ h
    obtain ⟨u,v⟩ := mem_product.mp h
    obtain ⟨a,c,r₁⟩ := mem_hit.mp u
    obtain ⟨b,d,r₂⟩ := mem_hit.mp v
    exact mem_hit.mpr ⟨union_subset_union a b,c.union d r₁ r₂,mem_union_left _ r₁⟩
  · intro t ht
    exact cover_inter (mem_hit.mp ht).1
  · rintro ⟨x,y⟩ h
    obtain ⟨u,v⟩ := mem_product.mp h
    obtain ⟨a,_,r₁⟩ := mem_hit.mp u
    obtain ⟨b,_,r₂⟩ := mem_hit.mp v
    exact Prod.ext (j.inter_union a b r₁)
      (show (x ∪ y) ∩ B = y by rw [union_comm, j.symm.inter_union b a r₂])

theorem Join.sum (j : Join E A B r) :
    N E ((A ∪ B).erase r) = N E (A.erase r) + N E (B.erase r) := by
  rw [erase_union_distrib,j.separate.N_sum]

theorem Join.count (j : Join E A B r) :
    N E (A ∪ B) = H E A r * H E B r + (N E (A.erase r) + N E (B.erase r)) := by
  rw [count_split _ _ r, j.product, j.sum]

end Four
