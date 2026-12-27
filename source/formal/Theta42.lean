import Arms42

/-! # The actual three paths of a theta block, including the possible direct edge -/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E P Q R : Edges α} {S : Finset α} {r s x : α}

theorem Arm.positive (a : Arm P r s) : 0 < P.card := by
  obtain ⟨e,he,_⟩ := mem_biUnion.mp a.left
  exact card_pos.mpr ⟨e,he⟩

theorem Arm.length (a : Arm P r s) (g : On P S) :
    P.card + 1 = (verts P).card := path_size g.support a.diff a.left a.right a.degree

theorem Arm.one (a : Arm P r s) (g : On P S) (p : P.card = 1) :
    adj P r s := by
  have z : verts P = {r,s} := by
    symm
    apply eq_of_subset_of_card_le (by simp [insert_subset_iff,a.left,a.right])
    rw [←a.length g,p,card_pair a.diff]
  obtain ⟨y,e⟩ := endpoint g a.left
  have b := end_mem e.flip
  rw [z,mem_insert,mem_singleton] at b
  rwa [← b.resolve_left (edge_info g e).2.2.symm]

theorem Arm.at_most_one (a : Arm P r s) (b : Arm Q r s) (g : On P S) (j : On Q S)
    (d : Disjoint P Q) : ¬(P.card = 1 ∧ Q.card = 1) :=
  fun h ↦ disjoint_left.mp d (a.one g h.1) (b.one j h.2)

structure ThreeArms (E : Edges α) (S : Finset α) (r s : α) (P Q R : Edges α) : Prop where
  graph : On E S
  support : verts E = S
  cover : P ∪ Q ∪ R = E
  first : Arm P r s
  second : Arm Q r s
  third : Arm R r s
  d₁ : Disjoint P Q
  d₂ : Disjoint P R
  d₃ : Disjoint Q R
  m₁ : verts P ∩ verts Q = {r,s}
  m₂ : verts P ∩ verts R = {r,s}
  m₃ : verts Q ∩ verts R = {r,s}

def Theta (E : Edges α) (S : Finset α) :=
  ∃ r s P Q R, ThreeArms E S r s P Q R

theorem verts_union (P Q : Edges α) : verts (P ∪ Q) = verts P ∪ verts Q := by
  ext t
  simp [verts,or_and_right,exists_or]

theorem ThreeArms.parameters (a : ThreeArms E S r s P Q R) :
    0 < P.card ∧ 0 < Q.card ∧ 0 < R.card ∧
    ¬(P.card = 1 ∧ Q.card = 1) ∧ ¬(P.card = 1 ∧ R.card = 1) ∧
    ¬(Q.card = 1 ∧ R.card = 1) ∧ S.card + 1 = P.card + Q.card + R.card := by
  have g := a.graph
  rw [←a.cover] at g
  have gp := g.mono (show P ⊆ P ∪ Q ∪ R from subset_union_left.trans subset_union_left)
  have gq := g.mono (show Q ⊆ P ∪ Q ∪ R from subset_union_right.trans subset_union_left)
  have gr := g.mono (show R ⊆ P ∪ Q ∪ R from subset_union_right)
  refine ⟨a.first.positive,a.second.positive,a.third.positive,a.first.at_most_one a.second gp gq a.d₁,
    a.first.at_most_one a.third gp gr a.d₂,a.second.at_most_one a.third gq gr a.d₃,?_⟩
  have x := card_union_add_card_inter (verts P) (verts Q)
  have y := card_union_add_card_inter (verts P ∪ verts Q) (verts R)
  have z := a.support
  rw [←a.cover,verts_union,verts_union] at z
  rw [a.m₁,card_pair a.first.diff] at x
  rw [z,union_inter_distrib_right,a.m₂,a.m₃,union_idempotent,card_pair a.first.diff] at y
  rw [←a.first.length gp,←a.second.length gq] at x
  rw [←a.third.length gr] at y
  omega

theorem Ends.theta (h : Ends E S r s) : Theta E S := by
  obtain ⟨A,B,C,ab,ac,bc,q⟩ := card_eq_three.mp h.three
  have a := h.arm (show A ∈ cycles E by rw [q];simp)
  have b := h.arm (show B ∈ cycles E by rw [q];simp)
  have c := h.arm (show C ∈ cycles E by rw [q];simp)
  obtain ⟨cov,u,v,w⟩ := h.partition ab ac bc q
  have t : verts E = S := by
    apply Finset.Subset.antisymm h.graph.verts_sub
    intro i hi
    exact in_support (show 0 < (nb E S i).card by rw [h.degree i hi]; split <;> decide)
  exact ⟨r,s,_,_,_,h.graph,t,cov,a,b,c,u,v,w,h.meet a b sdiff_subset sdiff_subset u,
    h.meet a c sdiff_subset sdiff_subset v,h.meet b c sdiff_subset sdiff_subset w⟩

theorem Block.theta (b : Block E S) (g : On E S) (h : D E = 3) :
    Theta E S := by
  obtain ⟨_,_,t⟩ := b.ends g h
  exact t.theta

end Four
