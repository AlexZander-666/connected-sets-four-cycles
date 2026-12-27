import Parity42

/-!
# Passing between neighbor pairs and circuits

Deleting the distinguished vertex leaves both endpoints of any used pair in one
component. Conversely, any two neighbors in the same component produce a circuit.
-/
open Finset
open scoped Classical symmDiff
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E F C R : Edges α} {S T : Finset α} {r x y z : α}

theorem balanced.through (h : balanced E) {e : Finset α} (he : e ∈ E) :
    ∃ C ∈ cycles E, e ∈ C := by
  let P := E.powerset.filter fun G ↦ e ∈ G ∧ balanced G
  have a : E ∈ P := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,he,h⟩
  obtain ⟨C,hc,k⟩ := exists_min_image P card ⟨E,a⟩
  obtain ⟨s,ec,b⟩ := mem_filter.mp hc
  have sub := mem_powerset.mp s
  have eq : ∀ R ⊆ C, e ∈ R → balanced R → R = C := by
    intro R rc er br
    exact eq_of_subset_of_card_le rc (k R (mem_filter.mpr
      ⟨mem_powerset.mpr (rc.trans sub),er,br⟩))
  refine ⟨C, mem_cycles.mpr ⟨sub,⟨e,ec⟩,b,?_⟩,ec⟩
  intro R rc ne br
  by_cases er : e ∈ R
  · exact eq _ rc er br
  have ex : e ∈ C ∆ R := by simp [Finset.symmDiff_def,ec,er]
  have xx := eq _ (xor_sub Subset.rfl rc) ex (b.xor br)
  obtain ⟨w,hw⟩ := ne
  have h' : w ∈ C ∆ R := xx.symm ▸ rc hw
  simp [Finset.symmDiff_def,hw,rc hw] at h'

theorem pair_inj : ({r,x} : Finset α) = {r,y} ↔ x = y := by
  constructor
  · intro h
    have a : x ∈ ({r,y} : Finset α) := h ▸ (show x ∈ ({r,x} : Finset α) by simp)
    have b : y ∈ ({r,x} : Finset α) := h.symm ▸ (show y ∈ ({r,y} : Finset α) by simp)
    simp only [mem_insert,mem_singleton] at a b
    grind
  · rintro rfl; rfl

theorem balanced.partner (b : balanced E) (g : On E S) (e : adj E r x) :
    ∃ y ∈ S.erase r, adj E r y ∧ x ≠ y ∧ Link E (S.erase r) x y := by
  obtain ⟨hr,hx,n⟩ := edge_info g e
  have xp := mem_erase.mpr ⟨n.symm,hx⟩
  let A := comp E (S.erase r) x
  have ax : x ∈ A := mem_comp_self E xp
  have ar : r ∉ A := fun a ↦ (mem_erase.mp (comp_sub _ _ _ a)).1 rfl
  by_contra! hn
  have allx : ∀ z ∈ A, adj E r z → z = x := by
    intro z az ez
    obtain ⟨a,c⟩ := mem_comp.mp az
    by_contra ne
    exact hn z a ez (Ne.symm ne) c
  have aux : ∀ u ∈ S, ∀ v ∈ S, adj E u v → u ∈ A → v ∉ A →
      ({u,v} : Finset α) = {r,x} := by
    intro u _ v hv uv au av
    by_cases vr : v = r
    · subst v
      rw [allx u au uv.flip,pair_comm]
    exact (av (comp_closed au (mem_erase.mpr ⟨vr,hv⟩) uv)).elim
  apply b.no_single (· ∈ A) {r,x}
  refine eq_singleton_iff_unique_mem.mpr ⟨mem_cut.mpr ⟨e,splits_pair.mpr
    (fun h ↦ ar (h.mpr ax))⟩,?_⟩
  intro t ht
  obtain ⟨a,z⟩ := mem_cut.mp ht
  obtain ⟨u,hu,v,hv,_,rfl⟩ := g t a
  have p := splits_pair.mp z
  by_cases au : u ∈ A
  · exact aux u hu v hv a au (fun av ↦ p (iff_of_true au av))
  · have av : v ∈ A := by_contra fun av ↦ p (iff_of_false au av)
    exact (pair_comm ..).trans (aux v hv u hu (adj.flip a) av au)

theorem nb_mono (s : F ⊆ E) (S : Finset α) (r : α) : nb F S r ⊆ nb E S r := by
  intro u hu
  obtain ⟨x,e⟩ := mem_nb.mp hu
  exact mem_nb.mpr ⟨x,s e⟩

theorem cycle_pair (g : On E S) (a : adj E r x) (b : adj E r y)
    (n : x ≠ y) (l : Link E (S.erase r) x y) :
    ∃ C ∈ cycles E, nb C S r = {x,y} := by
  obtain ⟨P,p,f⟩ := l.flow
  let M := (P ∆ ({{y,r}} : Edges α)) ∆ {{r,x}}
  have m : M ⊆ E := xor_sub (xor_sub (p.trans (clip_sub _ _))
    (singleton_subset_iff.mpr b.flip)) (singleton_subset_iff.mpr a)
  have bal : balanced M := ((f.add (flow_one y r)).add (flow_one r x)).close
  have row : ∀ w, adj M r w ↔ w = x ∨ w = y := by
    intro w
    have no : ({r,w} : Finset α) ∉ P := by
      intro e
      have t := (mem_filter.mp (p e)).2
      exact notMem_erase r S (t (by simp))
    simp only [adj,M,Finset.symmDiff_def,mem_union,mem_sdiff,mem_singleton,no,
      pair_comm y r,pair_inj]
    grind
  obtain ⟨C,c,e⟩ := bal.through ((row x).mpr (Or.inl rfl))
  obtain ⟨sc,cc⟩ := mem_cycles.mp c
  obtain ⟨v,_,ev,nv,_⟩ := cc.even.partner (g.mono (sc.trans m)) e
  have vy := ((row v).mp (sc ev)).resolve_left nv.symm
  subst v
  refine ⟨C,cycles_mono m c,?_⟩
  ext z
  simp only [mem_nb,mem_insert,mem_singleton]
  refine ⟨fun h ↦ (row _).mp (sc h.2),?_⟩
  rintro (rfl|rfl)
  · exact ⟨(edge_info g a).2.1,e⟩
  · exact ⟨(edge_info g b).2.1,ev⟩

theorem Circuit.row (c : Circuit C) (g : On C S) (a : adj C r x) :
    ∃ y, x ≠ y ∧ nb C S r = {x,y} := by
  obtain ⟨y,_,e,n,l⟩ := c.even.partner g a
  obtain ⟨F,hf,v⟩ := cycle_pair g a e n l
  obtain ⟨s,b⟩ := mem_cycles.mp hf
  rw [c.min F s b.ne b.even] at v
  exact ⟨y,n,v⟩

theorem Circuit.degree (c : Circuit C) (g : On C S) (a : adj C r x) :
    (nb C S r).card = 2 := by
  obtain ⟨y,n,eq⟩ := c.row g a
  rw [eq,card_pair n]

theorem block_pairs (a : On E S) (_hr : r ∈ S) (c : Conn E (S.erase r)) :
    (nb E S r).powersetCard 2 ⊆ (cycles E).image (fun C ↦ nb C S r) := by
  intro t ht
  obtain ⟨s,h⟩ := mem_powersetCard.mp ht
  obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp h
  obtain ⟨hx,ax⟩ := mem_nb.mp (s (show x ∈ ({x,y} : Finset α) by simp))
  obtain ⟨hy,ay⟩ := mem_nb.mp (s (show y ∈ ({x,y} : Finset α) by simp))
  have x' := mem_erase.mpr ⟨(edge_info a ax).2.2.symm,hx⟩
  have y' := mem_erase.mpr ⟨(edge_info a ay).2.2.symm,hy⟩
  exact mem_image.mpr (cycle_pair a ax ay n (c.2 _ x' _ y'))

theorem choose_le (a : On E S) (hr : r ∈ S) (c : Conn E (S.erase r)) :
    (nb E S r).card.choose 2 ≤ D E := by
  rw [← card_powersetCard]
  exact (card_le_card (block_pairs a hr c)).trans card_image_le

theorem degree_le (a : On E S) (b : Block E S) (m : D E ≤ 4) (hr : r ∈ S) :
    (nb E S r).card ≤ 3 := by
  by_contra! h
  have l := (Nat.choose_le_choose 2 (show 4 ≤ (nb E S r).card from h)).trans
    ((choose_le a hr (b.2 r hr)).trans m)
  exact absurd l (by decide)

end Four
