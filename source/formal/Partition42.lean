import Block42
import Join42

/-! # Separating at a cut vertex preserves every actual cycle in exactly one part. -/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E F C R : Edges α} {S T A B X Y : Finset α} {x y z r : α} {e : Finset α}

theorem Join.edge_side (j : Join E A B r) (p : On E (A ∪ B)) (he : e ∈ E) :
    e ⊆ A ∨ e ⊆ B := by
  obtain ⟨u,hu,v,hv,_,rfl⟩ := p e he
  have h₁ := j.left
  have h₂ := j.right
  simp only [mem_union] at hu hv
  simp only [insert_subset_iff,singleton_subset_iff]
  by_cases a : u = r
  · subst u; tauto
  by_cases b : v = r
  · subst v; tauto
  rcases hu with uA|uB <;> rcases hv with vA|vB
  · exact Or.inl ⟨uA,vA⟩
  · exact (j.2 _ uA a _ vB b he).elim
  · exact (j.2 _ vA b _ uB a (adj.flip he)).elim
  · exact Or.inr ⟨uB,vB⟩

theorem Join.edge_cover (j : Join E A B r) (p : On E (A ∪ B)) :
    clip E A ∪ clip E B = E := by
  refine Finset.Subset.antisymm (union_subset (clip_sub ..) (clip_sub ..)) ?_
  intro e he
  exact mem_union.mpr ((j.edge_side p he).imp (fun a ↦ mem_filter.mpr ⟨he,a⟩)
    (fun b ↦ mem_filter.mpr ⟨he,b⟩))

theorem Join.descend (j : Join E A B r) (s : C ⊆ E) : Join C A B r :=
  ⟨j.1,fun x a b y c d e ↦ j.2 x a b y c d (s e)⟩

theorem Join.restrict_balanced (j : Join E A B r) (p : On E (A ∪ B)) (b : balanced E) :
    balanced (clip E A) := by
  intro f
  let g := fun x ↦ if x ∈ A then f x else f r
  have c : cut (clip E A) f = cut E g := by
    ext e
    simp only [mem_cut,clip,mem_filter,and_assoc]
    refine and_congr_right fun he ↦ ?_
    obtain ⟨x,_,y,_,_,rfl⟩ := p e he
    rcases j.edge_side p he with a | b
    · have hx := a (show x ∈ ({x,y} : Finset α) by simp)
      have hy := a (show y ∈ ({x,y} : Finset α) by simp)
      simp [a,g,hx,hy]
    · have aux : ∀ z ∈ B, (g z ↔ f r) := by
        intro z hz
        by_cases za : z ∈ A
        · simp [g,j.uniq za hz]
        · simp [g,za]
      have hx := b (show x ∈ ({x,y} : Finset α) by simp)
      have hy := b (show y ∈ ({x,y} : Finset α) by simp)
      have u := (aux x hx).trans (aux y hy).symm
      rw [splits_pair,splits_pair]
      refine ⟨fun h ↦ ?_,fun h ↦ (h u).elim⟩
      obtain ⟨s,n⟩ := h
      have qx := j.uniq (s (show x ∈ ({x,y} : Finset α) by simp)) hx
      have qy := j.uniq (s (show y ∈ ({x,y} : Finset α) by simp)) hy
      exact (n (by rw [qx,qy])).elim
  rw [c]
  exact b g

theorem Join.cycle_side (j : Join E A B r) (p : On E (A ∪ B)) (h : C ∈ cycles E) :
    C ∈ cycles (clip E A) ∨ C ∈ cycles (clip E B) := by
  obtain ⟨s,c⟩ := mem_cycles.mp h
  have k := j.descend s
  by_cases t : (clip C A).Nonempty
  · have eq := c.min _ (clip_sub ..) t (k.restrict_balanced (p.mono s) c.even)
    left
    refine mem_cycles.mpr ⟨?_,c⟩
    intro e he
    exact mem_filter.mpr ⟨s he, (mem_filter.mp (show e ∈ clip C A by rwa [eq])).2⟩
  · right
    refine mem_cycles.mpr ⟨?_,c⟩
    intro e he
    have eB := (j.edge_side p (s he)).resolve_left
      (fun eA ↦ t ⟨e,mem_filter.mpr ⟨he,eA⟩⟩)
    exact mem_filter.mpr ⟨s he,eB⟩

theorem Join.cycle_disjoint (j : Join E A B r) (p : On E (A ∪ B)) :
    Disjoint (cycles (clip E A)) (cycles (clip E B)) := by
  apply disjoint_left.mpr
  intro C ca cb
  obtain ⟨e,he⟩ := (mem_cycles.mp ca).2.ne
  obtain ⟨a,u⟩ := mem_filter.mp ((mem_cycles.mp ca).1 he)
  have v := (mem_filter.mp ((mem_cycles.mp cb).1 he)).2
  obtain ⟨x,_,y,_,n,rfl⟩ := p e a
  have hx : x ∈ ({x,y} : Finset α) := by simp
  have hy : y ∈ ({x,y} : Finset α) := by simp
  exact n ((j.uniq (u hx) (v hx)).trans (j.uniq (u hy) (v hy)).symm)

theorem Join.cycles (j : Join E A B r) (p : On E (A ∪ B)) :
    D E = D (clip E A) + D (clip E B) := by
  have e : Four.cycles E = Four.cycles (clip E A) ∪ Four.cycles (clip E B) := by
    refine Finset.Subset.antisymm (fun _ h ↦ mem_union.mpr (j.cycle_side p h)) ?_
    exact union_subset (cycles_mono (clip_sub ..)) (cycles_mono (clip_sub ..))
  unfold D
  rw [e,card_union_of_disjoint (j.cycle_disjoint p)]

end Four
