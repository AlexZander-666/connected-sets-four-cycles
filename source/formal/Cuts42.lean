import Glue42

/-!
# Separating branches and strict concentration

In an extremal graph every nontrivial hanging piece is attached at a maximizing
vertex of the remainder. With two distinct cuts the two required inequalities conflict.
-/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E : Edges α} {S X Y A B : Finset α} {x y z r : α}

def Cut (E : Edges α) (S : Finset α) (r : α) : Prop :=
  r ∈ S ∧ ¬ Conn E (S.erase r)

structure Side (E : Edges α) (S : Finset α) (r : α) (X : Finset α) : Prop where
  root : r ∈ S
  sub : X ⊆ S.erase r
  conn : Conn E X
  closed : ∀ a ∈ X, ∀ b ∈ S, b ≠ r → adj E a b → b ∈ X

theorem Side.out (h : Side E S r X) : r ∉ X := fun a ↦ notMem_erase _ _ (h.sub a)
theorem Side.ins (h : Side E S r X) : X ⊆ S := h.sub.trans (erase_subset ..)
theorem Side.rest (h : Side E S r X) : r ∈ S \ X := mem_sdiff.mpr ⟨h.root,h.out⟩

theorem Side.cover (h : Side E S r X) : S \ X ∪ insert r X = S := by
  ext v
  have u : v ∈ X → v ∈ S := fun a ↦ h.ins a
  have i : v = r → v ∈ S := fun eq ↦ eq ▸ h.root
  simp only [mem_union,mem_sdiff,mem_insert]
  tauto

theorem Side.join (h : Side E S r X) : Join E (S \ X) (insert r X) r := by
  constructor
  · ext a
    have u : a = r → a ∈ S \ X := fun e ↦ e ▸ h.rest
    have v : a ∈ S \ X → a ∉ X := fun p ↦ (mem_sdiff.mp p).2
    simp only [mem_inter,mem_insert,mem_singleton]
    tauto
  intro a ha na b hb n e
  exact (mem_sdiff.mp ha).2 (h.closed _ ((mem_insert.mp hb).resolve_left n)
    a (mem_sdiff.mp ha).1 na e.flip)

theorem Side.with_root (h : Side E S r X) (c : Conn E S) : Conn E (insert r X) :=
  h.join.symm.connected_left (by rw [union_comm,h.cover];exact c)

theorem Side.touches (h : Side E S r X) (c : Conn E S) : ∃ a ∈ X, adj E a r := by
  obtain ⟨x,hx⟩ := h.conn.1
  obtain ⟨a,_,b,hb,ax,nb,e⟩ := c.cross (· ∈ X) (h.ins hx) hx h.root h.out
  by_cases n : b = r
  · subst b; exact ⟨a,ax,e⟩
  exact (nb (h.closed _ ax _ hb n e)).elim

theorem Side.H_two (h : Side E S r X) (c : Conn E S) : 2 ≤ H E (insert r X) r := by
  obtain ⟨u,hu⟩ := h.conn.1
  exact (h.with_root c).H_two (mem_insert_self ..) (mem_insert_of_mem hu)
    (mem_erase.mp (h.sub hu)).1

theorem component_side (hr : r ∈ S) (hx : x ∈ S.erase r) (E : Edges α) :
    Side E S r (comp E (S.erase r) x) :=
  ⟨hr,comp_sub ..,comp_conn E hx,fun _ a _ b n e ↦ comp_closed a (mem_erase.mpr ⟨n,b⟩) e⟩

theorem Cut.other (h : Cut E S r) (hx : x ∈ S) (n : x ≠ r) :
    ∃ X, Side E S r X ∧ x ∉ X := by
  have a := mem_erase.mpr ⟨n,hx⟩
  by_contra! p
  apply h.2
  apply conn_of_root a
  intro y hy
  exact (mem_comp.mp (p _ (component_side h.1 hy E))).2.symm

theorem Side.independent (a : Side E S x X) (b : Side E S y Y)
    (n : y ∉ X) (m : x ∉ Y) (c : Conn E S) (ne : x ≠ y) : Disjoint X Y := by
  obtain ⟨u,hu,e⟩ := b.touches c
  refine disjoint_left.mpr ?_
  intro v vx vy
  have f : Flat E Y (· ∈ X) := by
    intro i hi j hj ij
    have q : i ≠ x := fun h ↦ m (h ▸ hi)
    have p : j ≠ x := fun h ↦ m (h ▸ hj)
    exact ⟨fun t ↦ a.closed i t j (b.ins hj) p ij,fun t ↦ a.closed j t i (b.ins hi) q ij.flip⟩
  have ux := (b.conn.2 v vy u hu _ f).mp vx
  exact n (a.closed u ux y b.root ne.symm e)

theorem Best.side_root (h : Best E S) (a : Side E S r X) (xA : x ∈ S \ X) :
    H E (S \ X) x ≤ H E (S \ X) r := by
  have q : Best E (S \ X ∪ insert r X) := by rw [a.cover];exact h
  exact q.root a.join xA (a.H_two h.conn)

theorem Join.compare (j : Join E A B r) (xa : x ∈ A) (ne : x ≠ r)
    (k : H E (A ∪ B) r ≤ H E (A ∪ B) x) :
    H E (A.erase x) r * H E B r ≤ H E (A.erase r) x := by
  have z : x ∉ B := fun b ↦ ne (j.uniq xa b)
  have p := j.small (erase_subset x A) Subset.rfl (mem_erase.mpr ⟨ne.symm,j.left⟩) j.right
  have d := count_split E (A ∪ B) x
  have e := count_split E (A ∪ B) r
  rw [erase_union_distrib, erase_eq_of_notMem z,p.count,erase_right_comm] at d
  rw [j.sum, count_split E (A.erase r) x] at e
  omega

theorem Best.cut_unique (h : Best E S) (a : Cut E S x) (b : Cut E S y) : x = y := by
  by_contra ne
  obtain ⟨X,l,ny⟩ := a.other b.1 (Ne.symm ne)
  obtain ⟨Y,k,nx⟩ := b.other a.1 ne
  let M := S \ (X ∪ Y)
  have d := l.independent k ny nx h.conn ne
  have xm : x ∈ M := mem_sdiff.mpr ⟨a.1,fun e ↦ (mem_union.mp e).elim l.out nx⟩
  have ym : y ∈ M := mem_sdiff.mpr ⟨b.1,fun e ↦ (mem_union.mp e).elim ny k.out⟩
  have jx := l.join.small (show M ⊆ S \ X by
    intro i hi; simp [M] at hi; exact mem_sdiff.mpr ⟨hi.1,hi.2.1⟩) Subset.rfl xm l.join.right
  have jy := k.join.small (show M ⊆ S \ Y by
    intro i hi; simp [M] at hi; exact mem_sdiff.mpr ⟨hi.1,hi.2.2⟩) Subset.rfl ym k.join.right
  have mx : M ∪ insert x X = S \ Y := by
    ext i
    have t : i = x → i ∈ S ∧ i ∉ Y := fun e ↦ e ▸ ⟨a.1,nx⟩
    have u : i ∈ X → i ∈ S ∧ i ∉ Y := fun e ↦ ⟨l.ins e,disjoint_left.mp d e⟩
    simp only [M,mem_sdiff,mem_union,mem_insert]
    tauto
  have my : M ∪ insert y Y = S \ X := by
    ext i
    have t : i = y → i ∈ S ∧ i ∉ X := fun e ↦ e ▸ ⟨b.1,ny⟩
    have u : i ∈ Y → i ∈ S ∧ i ∉ X := fun e ↦ ⟨k.ins e,disjoint_left.mp d.symm e⟩
    simp only [M,mem_sdiff,mem_union,mem_insert]
    tauto
  have ex := jx.compare ym (Ne.symm ne) (by rw [mx];exact h.side_root k (mem_sdiff.mpr ⟨a.1,nx⟩))
  have ey := jy.compare xm ne (by rw [my];exact h.side_root l (mem_sdiff.mpr ⟨b.1,ny⟩))
  have px := H_pos E (mem_erase.mpr ⟨ne,xm⟩)
  have py := H_pos E (mem_erase.mpr ⟨Ne.symm ne,ym⟩)
  have ux := Nat.mul_le_mul_left (H E (M.erase y) x) (l.H_two h.conn)
  have uy := Nat.mul_le_mul_left (H E (M.erase x) y) (k.H_two h.conn)
  omega

theorem Legal.some_cut (h : Legal E S) : ∃ r, Cut E S r := by
  by_contra! k
  have b : Block E S := ⟨h.conn,fun x hx ↦ by_contra fun n ↦ k x ⟨hx,n⟩⟩
  have t := block_dichotomy h.graph b h.four.le
  have := h.four
  omega

end Four
