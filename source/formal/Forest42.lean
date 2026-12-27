import Result42

/-! # Edge counts for forests and the degree sum identity -/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E F : Edges α} {S A B : Finset α} {r x y : α}

theorem degree_sum (g : On E S) : (∑ x ∈ S, (nb E S x).card) = 2 * E.card := by
  calc
    _ = ∑ x ∈ S, ∑ e ∈ E, if x ∈ e then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro x _
      rw [incident g,sum_boole,Nat.cast_id]
    _ = ∑ e ∈ E, 2 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e he
      have t : S.filter (fun x ↦ x ∈ e) = e := by
        ext v
        exact mem_filter.trans ⟨fun h ↦ h.2,fun h ↦ ⟨g.sub he h,h⟩⟩
      rw [sum_boole,Nat.cast_id,t]
      exact (mem_powersetCard.mp (On.iff_sub.mp g he)).2
    _ = _ := by simp [mul_comm]

omit [DecidableEq α] in
theorem acyclic_sub (a : cycles E = ∅) (s : F ⊆ E) : cycles F = ∅ := by
  apply eq_empty_of_forall_notMem
  intro C h
  exact notMem_empty _ (a ▸ cycles_mono s h)

theorem flat_bound (g : On E S) {f : α → Prop} (h : Flat E S f) :
    E.card ≤ (clip E (S.filter f)).card + (clip E (S.filter fun z ↦ ¬ f z)).card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro e he
  obtain ⟨x,hx,y,hy,_,rfl⟩ := g e he
  have p := h x hx y hy he
  by_cases u : f x
  · exact mem_union_left _ (mem_filter.mpr ⟨he,by simp [insert_subset_iff,hx,hy,u,p.mp u]⟩)
  have v : ¬ f y := fun j ↦ u (p.mpr j)
  exact mem_union_right _ (mem_filter.mpr ⟨he,by simp [insert_subset_iff,hx,hy,u,v]⟩)

theorem forest_size (g : On E S) (a : cycles E = ∅) (n : S.Nonempty) :
    E.card + 1 ≤ S.card := by
  induction S using Finset.strongInductionOn generalizing E with
  | _ S ih =>
    by_cases emp : E = ∅
    · subst E; exact card_pos.mpr n
    obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr emp
    obtain ⟨x,hx,y,hy,_,rfl⟩ := g e he
    obtain ⟨f,px,py,p⟩ := forest_cut g a he
    let F := E.erase {x,y}
    have gg : On F S := g.mono (erase_subset ..)
    have aa : cycles F = ∅ := acyclic_sub a (erase_subset ..)
    have b := flat_bound gg p
    have l := ih (S.filter f) ⟨filter_subset ..,fun q ↦ py (mem_filter.mp (q hy)).2⟩
      (gg.restrict _) (acyclic_sub aa (clip_sub ..)) ⟨x,mem_filter.mpr ⟨hx,px⟩⟩
    have t := ih (S.filter fun z ↦ ¬ f z)
      ⟨filter_subset ..,fun q ↦ (mem_filter.mp (q hx)).2 px⟩
      (gg.restrict _) (acyclic_sub aa (clip_sub ..)) ⟨y,mem_filter.mpr ⟨hy,py⟩⟩
    have k : F.card + 1 = E.card := card_erase_add_one he
    have d := card_filter_add_card_filter_not (s:=S) f
    omega

theorem forest_conn (g : On E S) (a : cycles E = ∅) (e : E.card + 1 = S.card) :
    Conn E S := by
  refine ⟨card_pos.mp (by omega),?_⟩
  have aux (x : α) (hx : x ∈ S) (y : α) (hy : y ∈ S) (f : α → Prop) (h : Flat E S f)
      (fx : f x) : f y := by
    by_contra fy
    have b := flat_bound g h
    have l := forest_size (g.restrict (S.filter f)) (acyclic_sub a (clip_sub ..))
      ⟨x,mem_filter.mpr ⟨hx,fx⟩⟩
    have t := forest_size (g.restrict (S.filter fun z ↦ ¬ f z)) (acyclic_sub a (clip_sub ..))
      ⟨y,mem_filter.mpr ⟨hy,fy⟩⟩
    have d := card_filter_add_card_filter_not (s:=S) f
    omega
  intro x hx y hy f h
  exact ⟨aux x hx y hy f h,aux y hy x hx f h⟩

theorem erase_size (g : On E S) (r : α) :
    (clip E (S.erase r)).card + (nb E S r).card = E.card := by
  have eq : clip E (S.erase r) = E.filter fun e ↦ r ∉ e := by
    ext e
    simp only [clip,mem_filter]
    refine and_congr_right fun h ↦ ?_
    exact ⟨fun t u ↦ notMem_erase r S (t u),fun j _ hx ↦
      mem_erase.mpr ⟨fun e ↦ j (e ▸ hx),g.sub h hx⟩⟩
  rw [incident g,eq,add_comm]
  exact card_filter_add_card_filter_not (fun e ↦ r ∈ e)

end Four
