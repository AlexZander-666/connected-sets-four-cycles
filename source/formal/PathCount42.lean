import Theta42

/-! # Each theta has three actual cycles, regardless of its arm lengths -/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E P Q R : Edges α} {S A B : Finset α} {r s x : α}

theorem Conn.edge_count (c : Conn E S) : S.card ≤ E.card + 1 := by
  let L := S.powerset.filter fun T ↦ T.card ≤ (clip E T).card + 1
  obtain ⟨r,hr⟩ := c.1
  have e : {r} ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hr),by simp⟩
  obtain ⟨A,h,k⟩ := exists_max_image L card ⟨_,e⟩
  obtain ⟨p,q⟩ := mem_filter.mp h
  have sub := mem_powerset.mp p
  by_cases z : S ⊆ A
  · exact (card_le_card z).trans (q.trans (Nat.add_le_add_right (card_le_card (clip_sub ..)) _))
  obtain ⟨x,hx,n⟩ := not_subset.mp z
  have one := k _ e
  rw [card_singleton] at one
  obtain ⟨u,hu⟩ := card_pos.mp one
  obtain ⟨i,_,j,hj,ia,na,ij⟩ := c.cross (· ∈ A) (sub hu) hu hx n
  have strict : clip E A ⊂ clip E (insert j A) := by
    constructor
    · intro t ht
      obtain ⟨a,b⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨a,b.trans (subset_insert ..)⟩
    intro d
    have t : adj (clip E (insert j A)) i j := adj_clip.mpr
      ⟨ij,mem_insert_of_mem ia,mem_insert_self ..⟩
    exact na (adj_clip.mp (d t)).2.2
  have v := card_lt_card strict
  have h' : insert j A ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hj sub),
    by rw [card_insert_of_notMem na]; omega⟩
  have t := k _ h'
  rw [card_insert_of_notMem na] at t
  omega

theorem Conn.minimal (c : Conn E S) (g : On E S) (u : E.card + 1 = S.card) :
    cycles E = ∅ := by
  apply eq_empty_of_forall_notMem
  intro C h
  obtain ⟨t,p⟩ := mem_cycles.mp h
  obtain ⟨e,he⟩ := p.ne
  have v := (p.even.avoid_edge t g he c).edge_count
  have w := card_erase_add_one (t he)
  omega

theorem Arm.trim (a : Arm P r s) : Conn P ((verts P).erase r) := by
  have t : (nb P (verts P) r).card = 1 := by simpa using a.degree r a.left
  obtain ⟨w,h⟩ := card_eq_one.mp t
  have aux (x : α) (hx : x ∈ verts P) (q : adj P r x) : x = w := by
    have z := mem_nb.mpr ⟨hx,q⟩
    rwa [h,mem_singleton] at z
  refine ⟨⟨s,mem_erase.mpr ⟨a.diff.symm,a.right⟩⟩,?_⟩
  intro x hx y hy f k
  let b : α → Prop := fun i ↦ if i = r then f w else f i
  have d : Flat P (verts P) b := by
    intro i hi j hj ij
    by_cases u : i = r
    · subst i
      have j' := aux j hj ij
      subst j
      simp [b]
    by_cases v : j = r
    · subst j
      have i' := aux i hi ij.flip
      subst i
      simp [b]
    simpa [b,u,v] using k i (mem_erase.mpr ⟨u,hi⟩) j (mem_erase.mpr ⟨v,hj⟩) ij
  have z := a.conn.2 x (mem_erase.mp hx).2 y (mem_erase.mp hy).2 b d
  simpa only [b,if_neg (mem_erase.mp hx).1,if_neg (mem_erase.mp hy).1] using z

theorem union_degree (d : Disjoint P Q) (x : α) (S : Finset α) :
    (nb (P ∪ Q) S x).card = (nb P S x).card + (nb Q S x).card := by
  have eq : nb (P ∪ Q) S x = nb P S x ∪ nb Q S x := by
    ext i
    simp [adj,and_or_left]
  rw [eq,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ a b ↦ disjoint_left.mp d (mem_nb.mp a).2 (mem_nb.mp b).2

theorem ThreeArms.count (a : ThreeArms E S r s P Q R) : On E S ∧ Conn E S ∧ D E = 3 := by
  have u : P ⊆ E := by rw [←a.cover]; exact subset_union_left.trans subset_union_left
  have v : Q ⊆ E := by rw [←a.cover]; exact subset_union_right.trans subset_union_left
  have w : R ⊆ E := by rw [←a.cover]; exact subset_union_right
  have g := a.graph
  have t := a.support
  rw [←a.cover,verts_union,verts_union] at t
  have c : Conn E S := by
    rw [←t]
    exact ((a.first.conn.mono_edges u).union (a.second.conn.mono_edges v) a.first.right
      a.second.right).union (a.third.conn.mono_edges w) (mem_union_left _ a.first.right)
        a.third.right
  have h : Conn E (S.erase r) := by
    rw [←t,erase_union_distrib,erase_union_distrib]
    have i := mem_erase.mpr ⟨a.first.diff.symm,a.first.right⟩
    have j := mem_erase.mpr ⟨a.second.diff.symm,a.second.right⟩
    have k := mem_erase.mpr ⟨a.third.diff.symm,a.third.right⟩
    exact ((a.first.trim.mono_edges u).union (a.second.trim.mono_edges v) i j).union
      (a.third.trim.mono_edges w) (mem_union_left _ i) k
  have hr := (g.mono u).verts_sub a.first.left
  have d : Disjoint (P ∪ Q) R := disjoint_union_left.mpr ⟨a.d₂,a.d₃⟩
  have b : (nb E S r).card = 3 := by
    rw [←a.cover,union_degree d,union_degree a.d₁,nb_eq_support (g.mono u),
      nb_eq_support (g.mono v),nb_eq_support (g.mono w),a.first.degree r a.first.left,
      a.second.degree r a.second.left,a.third.degree r a.third.left]
    simp
  have x := erase_size g r
  have y : E.card = S.card + 1 := by
    rw [←a.cover,card_union_of_disjoint d,card_union_of_disjoint a.d₁]
    exact a.parameters.2.2.2.2.2.2.symm
  have m := ((conn_clip E Subset.rfl).mpr h).minimal (g.restrict (S.erase r))
    (by rw [card_erase_of_mem hr];omega)
  refine ⟨g,c,?_⟩
  rw [row_count g hr h m,b]
  rfl

end Four
