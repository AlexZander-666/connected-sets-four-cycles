import Cycle42

/-!
# The four-cycle budget inside a block

A cycle missing a three-valent vertex would have an edge in a second cycle
(the first edge of an ear). Removing that edge still leaves three cycles through
the vertex. We count these as distinct edge sets, including chorded cycles.
-/
open Finset
open scoped Classical symmDiff
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E F C R : Edges α} {S T : Finset α} {x y z r : α} {e : Finset α}

theorem outside_edge (g : On E S) (c : Conn E S)
    (a : On C S) (b : C.Nonempty) (n : C ≠ E) (sub : C ⊆ E) :
    ∃ x ∈ verts C, ∃ y, adj E x y ∧ ¬adj C x y := by
  by_contra! h
  have ft : Flat E S (· ∈ verts C) := by
    intro i _ j _ u
    exact ⟨fun w ↦ end_mem (h i w j u).flip,fun w ↦ end_mem (h j w i u.flip).flip⟩
  obtain ⟨w,hw⟩ := b
  obtain ⟨i,hi,j,_,_,rfl⟩ := a w hw
  apply n
  apply Finset.Subset.antisymm sub
  intro t ht
  obtain ⟨u,hu,v,_,_,rfl⟩ := g t ht
  exact h u ((c.2 _ hi _ hu _ ft).mp (end_mem hw)) v ht

theorem second_cycle (g : On E S) (b : Block E S)
    (h : C ∈ cycles E) (n : C ≠ E) :
    ∃ F ∈ cycles E, F ≠ C ∧ ∃ e ∈ C, e ∈ F := by
  obtain ⟨s,c⟩ := mem_cycles.mp h
  obtain ⟨x,hx,y,ey,ny⟩ := outside_edge g b.1 (g.mono s) c.ne n s
  obtain ⟨z,ez⟩ := endpoint (g.mono s) hx
  have yz : y ≠ z := by rintro rfl; exact ny ez
  obtain ⟨a,hy,u⟩ := edge_info g ey
  obtain ⟨_,hz,v⟩ := edge_info (g.mono s) ez
  obtain ⟨F,k,eq⟩ := cycle_pair g ey (s ez) yz ((b.2 x a).2 _
    (mem_erase.mpr ⟨u.symm,hy⟩) _ (mem_erase.mpr ⟨v.symm,hz⟩))
  have fy : adj F x y := (mem_nb.mp (show y ∈ nb F S x by rw [eq]; simp)).2
  have fz : adj F x z := (mem_nb.mp (show z ∈ nb F S x by rw [eq]; simp)).2
  exact ⟨F,k,fun p ↦ ny (p ▸ fy),_,ez,fz⟩

theorem clip_erase_edge (E : Edges α) (T e : Finset α) :
    clip (E.erase e) T = (clip E T).erase e := by
  ext a
  simp only [clip,mem_filter,mem_erase]
  tauto

theorem remove_pair (a : C ∈ cycles E) (b : F ∈ cycles E) (n : F ≠ C)
    (ce : e ∈ C) (fe : e ∈ F) : D (E.erase e) + 2 ≤ D E := by
  have z : cycles (E.erase e) ⊆ ((cycles E).erase C).erase F := by
    intro R h
    have p : e ∉ R := fun he ↦ notMem_erase e E ((mem_cycles.mp h).1 he)
    exact mem_erase.mpr ⟨fun eq ↦ p (eq ▸ fe),mem_erase.mpr
      ⟨fun eq ↦ p (eq ▸ ce),cycles_mono (erase_subset ..) h⟩⟩
  have l := card_le_card z
  have q := mem_erase.mpr ⟨n,b⟩
  unfold D
  have i := card_pos.mpr ⟨C,a⟩
  have j := card_pos.mpr ⟨F,q⟩
  rw [card_erase_of_mem q, card_erase_of_mem a] at l
  rw [card_erase_of_mem a] at j
  omega

theorem erase_free (g : On E S) (b : Block E S) (m : D E ≤ 4)
    (hr : r ∈ S) (d : (nb E S r).card = 3) : cycles (clip E (S.erase r)) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro C h
  have a := (mem_cycles.mp h).1
  have c := (mem_cycles.mp h).2
  have k := cycles_mono (clip_sub ..) h
  have n : C ≠ E := by
    intro eq
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (nb E S r).card by omega)
    have u := (g.restrict (S.erase r)).mono a
    rw [eq] at u
    exact notMem_erase r S (edge_info u (mem_nb.mp hy).2).1
  obtain ⟨F,hf,nf,e,ec,ef⟩ := second_cycle g b k n
  have loss := remove_pair k hf nf ec ef
  have cc := c.even.avoid_edge a (g.restrict (S.erase r)) ec
    ((conn_clip E (S:=S.erase r) Subset.rfl).mpr (b.2 r hr))
  rw [←clip_erase_edge,conn_clip _ Subset.rfl] at cc
  have eq : nb (E.erase e) S r = nb E S r := by
    ext v
    have ne : ({r,v} : Finset α) ≠ e := by
      rintro rfl
      exact notMem_erase r S ((mem_filter.mp (a ec)).2 (by simp))
    simp [adj,ne]
  have l := choose_le (g.mono (erase_subset e E)) hr cc
  rw [eq,d,show Nat.choose 3 2 = 3 from rfl] at l
  omega

theorem clip_no_root (g : On C S) (r : α) (empty : nb C S r = ∅) :
    C ⊆ clip C (S.erase r) := by
  intro t ht
  refine mem_filter.mpr ⟨ht,?_⟩
  obtain ⟨x,hx,y,hy,_,rfl⟩ := g t ht
  have u : x ≠ r := by
    intro a; subst x
    exact (notMem_empty y) (empty ▸ (mem_nb.mpr ⟨hy,ht⟩ : y ∈ nb C S r))
  have v : y ≠ r := by
    intro a; subst y
    exact (notMem_empty x) (empty ▸ (mem_nb.mpr ⟨hx,adj.flip ht⟩ : x ∈ nb C S r))
  simp [insert_subset_iff,hx,hy,u,v]

theorem sub_clip_of_free (g : On E S) (s : F ⊆ E) (empty : nb F S r = ∅) :
    F ⊆ clip E (S.erase r) := by
  intro e he
  exact mem_filter.mpr ⟨s he,(mem_filter.mp (clip_no_root (g.mono s) r empty he)).2⟩

theorem row_count (g : On E S) (hr : r ∈ S) (c : Conn E (S.erase r))
    (a : cycles (clip E (S.erase r)) = ∅) :
    D E = (nb E S r).card.choose 2 := by
  apply le_antisymm _ (choose_le g hr c)
  rw [← card_powersetCard]
  apply card_le_card_of_injOn (fun C ↦ nb C S r)
  · intro C h
    obtain ⟨s,k⟩ := mem_cycles.mp h
    have ne : (nb C S r).Nonempty := by
      by_contra e
      have t := sub_clip_of_free g s (not_nonempty_iff_eq_empty.mp e)
      exact notMem_empty C (a ▸ (mem_cycles.mpr ⟨t,k⟩ : C ∈ cycles (clip E (S.erase r))))
    obtain ⟨y,hy⟩ := ne
    exact mem_powersetCard.mpr ⟨nb_mono s S r,k.degree (g.mono s) (mem_nb.mp hy).2⟩
  · intro C h F j eq
    change nb C S r = nb F S r at eq
    obtain ⟨s,k⟩ := mem_cycles.mp h
    obtain ⟨t,l⟩ := mem_cycles.mp j
    by_contra ne
    have empty : nb (C ∆ F) S r = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      have iff : u ∈ nb C S r ↔ u ∈ nb F S r := by rw [eq]
      simp only [mem_nb,adj,Finset.symmDiff_def,mem_union,mem_sdiff] at hu iff
      tauto
    have sub := sub_clip_of_free g (xor_sub s t) empty
    obtain ⟨W,hW⟩ := xor_cycle k.even l.even ne
    exact notMem_empty W (a ▸ cycles_mono sub hW)

theorem block_three (g : On E S) (b : Block E S) (m : D E ≤ 4)
    (hr : r ∈ S) (d : (nb E S r).card = 3) : D E = 3 := by
  rw [row_count g hr (b.2 r hr) (erase_free g b m hr d),d]
  rfl

theorem block_dichotomy (g : On E S) (b : Block E S) (m : D E ≤ 4) :
    D E ≤ 1 ∨ D E = 3 := by
  by_cases h : ∃ r ∈ S, (nb E S r).card = 3
  · obtain ⟨r,hr,d⟩ := h
    exact Or.inr (block_three g b m hr d)
  left
  have deg : ∀ x ∈ S, (nb E S x).card ≤ 2 := by
    intro x hx
    have k := degree_le g b m hx
    have ne : (nb E S x).card ≠ 3 := fun e ↦ h ⟨x,hx,e⟩
    omega
  have full : ∀ C ∈ cycles E, C = E := by
    intro C hc
    obtain ⟨s,c⟩ := mem_cycles.mp hc
    exact fill_two g b.1 deg s c.ne c.even
  exact card_le_one.mpr fun _ u _ v ↦ (full _ u).trans (full _ v).symm

end Four
