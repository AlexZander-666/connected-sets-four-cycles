import Forest42

/-! # A three-cycle block has exactly two vertices of degree three -/
open Finset
open scoped Classical symmDiff
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E C F : Edges α} {S : Finset α} {r s x y : α}

theorem Block.min_degree (b : Block E S) (g : On E S) (p : 3 ≤ S.card)
    (hr : r ∈ S) : 2 ≤ (nb E S r).card := by
  have a : Bundle E r (S.erase r) := by
    refine ⟨notMem_erase r S,?_,?_,?_⟩
    · rwa [insert_erase hr]
    · rw [insert_erase hr];exact b.1
    intro v hv
    rw [insert_erase hr]
    exact b.2 v (mem_erase.mp hv).2
  have u := a.degree_min (by rw [card_erase_of_mem hr];omega)
  rwa [←nb_trim a.graph,insert_erase hr] at u

theorem Block.no_branch (b : Block E S) (g : On E S)
    (u : ∀ i ∈ S, (nb E S i).card ≤ 2) : D E ≤ 1 := by
  have t : ∀ C ∈ cycles E, C = E := by
    intro R hr
    obtain ⟨s,c⟩ := mem_cycles.mp hr
    exact fill_two g b.1 u s c.ne c.even
  exact card_le_one.mpr fun _ h _ k ↦ (t _ h).trans (t _ k).symm

structure Ends (E : Edges α) (S : Finset α) (r s : α) : Prop where
  graph : On E S
  block : Block E S
  three : D E = 3
  left : r ∈ S
  right : s ∈ S
  diff : r ≠ s
  degree : ∀ x ∈ S, (nb E S x).card = if x ∈ ({r,s} : Finset α) then 3 else 2

theorem Block.ends (b : Block E S) (g : On E S) (d : D E = 3) :
    ∃ r s, Ends E S r s := by
  have m : D E ≤ 4 := by omega
  have p : 3 ≤ S.card := by
    by_contra! h
    have v := g.small_acyclic (by omega)
    simp [D,v] at d
  let T := S.filter fun x ↦ (nb E S x).card = 3
  have t : T.Nonempty := by
    by_contra h
    have l := b.no_branch g (by
      intro i hi
      have u := degree_le g b m hi
      have a : (nb E S i).card ≠ 3 := fun e ↦ h ⟨i,mem_filter.mpr ⟨hi,e⟩⟩
      omega)
    omega
  obtain ⟨w,hw⟩ := t
  obtain ⟨a,k⟩ := mem_filter.mp hw
  have f := forest_size (g.restrict (S.erase w)) (erase_free g b m a k) (b.2 w a).1
  rw [card_erase_of_mem a] at f
  have v := erase_size g w
  have deg (x : α) (hx : x ∈ S) :
      (nb E S x).card = 2 + (if (nb E S x).card = 3 then 1 else 0) := by
    have hi := degree_le g b m hx
    have lo := b.min_degree g p hx
    split <;> omega
  have z : 2 * E.card = 2 * S.card + T.card := by
    rw [←degree_sum g,sum_congr (s₂:=S) rfl deg,sum_add_distrib,sum_boole,Nat.cast_id]
    simp [T,mul_comm]
  have tc : T.card = 2 := by
    have l := card_pos.mpr (show T.Nonempty from ⟨w,hw⟩)
    omega
  obtain ⟨r,s,n,e⟩ := card_eq_two.mp tc
  have tr : r ∈ T := by rw [e];simp
  have ts : s ∈ T := by rw [e];simp
  refine ⟨r,s,g,b,d,(mem_filter.mp tr).1,(mem_filter.mp ts).1,n,?_⟩
  intro i hi
  rw [←e]
  have eq : i ∈ T ↔ (nb E S i).card = 3 := by simp [T,hi]
  simp only [eq]
  have l := b.min_degree g p hi
  have u := degree_le g b m hi
  split <;> omega

theorem Ends.left_degree (h : Ends E S r s) : (nb E S r).card = 3 := by
  simpa using h.degree r h.left

theorem Ends.right_degree (h : Ends E S r s) : (nb E S s).card = 3 := by
  simpa using h.degree s h.right

theorem Block.must_pass (b : Block E S) (g : On E S) (m : D E ≤ 4) (hr : r ∈ S)
    (d : (nb E S r).card = 3) (c : C ∈ cycles E) : (nb C S r).card = 2 := by
  obtain ⟨u,a⟩ := mem_cycles.mp c
  have t : (nb C S r).Nonempty := by
    by_contra e
    have l := sub_clip_of_free g u (not_nonempty_iff_eq_empty.mp e)
    have z : C ∈ cycles (clip E (S.erase r)) := mem_cycles.mpr ⟨l,a⟩
    exact notMem_empty _ (erase_free g b m hr d ▸ z)
  obtain ⟨_,ht⟩ := t
  exact a.degree (g.mono u) (mem_nb.mp ht).2

theorem Block.row_inj (b : Block E S) (g : On E S) (m : D E ≤ 4) (hr : r ∈ S)
    (d : (nb E S r).card = 3) (h : C ∈ cycles E) (j : F ∈ cycles E)
    (eq : nb C S r = nb F S r) : C = F := by
  by_contra n
  obtain ⟨u,a⟩ := mem_cycles.mp h
  obtain ⟨v,k⟩ := mem_cycles.mp j
  have blank : nb (C ∆ F) S r = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    have p : z ∈ nb C S r ↔ z ∈ nb F S r := by rw [eq]
    simp only [mem_nb,adj,Finset.symmDiff_def,mem_union,mem_sdiff] at hz p
    tauto
  obtain ⟨W,t⟩ := xor_cycle a.even k.even n
  have z := cycles_mono (sub_clip_of_free g (xor_sub u v) blank) t
  exact notMem_empty _ (erase_free g b m hr d ▸ z)

end Four
