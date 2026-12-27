import Graph42

/-! # Rooted choices, exact star counts, and the deficit from an isolated root -/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E F : Edges α} {S T X Y : Finset α} {r x y : α}

def choices (E : Edges α) (X : Finset α) (r : α) :=
  X.powerset.filter fun t ↦ Conn E (insert r t)

@[simp] theorem mem_choices :
    T ∈ choices E X r ↔ T ⊆ X ∧ Conn E (insert r T) := by simp [choices]

theorem H_eq (E : Edges α) (hr : r ∉ X) :
    H E (insert r X) r = (choices E X r).card := by
  refine card_bij' (fun t _ ↦ t.erase r) (fun t _ ↦ insert r t) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨s,h,mem⟩ := mem_hit.mp ht
    refine mem_choices.mpr ⟨?_, by rwa [insert_erase mem]⟩
    intro i hi
    exact (mem_insert.mp (s (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
  · intro t ht
    obtain ⟨s,h⟩ := mem_choices.mp ht
    exact mem_hit.mpr ⟨insert_subset_insert r s,h,mem_insert_self ..⟩
  · intro t ht
    exact insert_erase (mem_hit.mp ht).2.2
  · intro t ht
    exact erase_insert (fun a ↦ hr ((mem_choices.mp ht).1 a))

theorem H_pos (E : Edges α) (hr : r ∈ S) : 0 < H E S r := by
  apply card_pos.mpr
  exact ⟨{r}, mem_hit.mpr ⟨singleton_subset_iff.mpr hr,conn_single E r,by simp⟩⟩

theorem Conn.H_two (c : Conn E S) (hr : r ∈ S) (hx : x ∈ S) (n : x ≠ r) :
    2 ≤ H E S r := by
  apply one_lt_card.mpr
  refine ⟨{r}, mem_hit.mpr ⟨singleton_subset_iff.mpr hr,conn_single E r,by simp⟩,
    S, mem_hit.mpr ⟨Subset.rfl,c,hr⟩, ?_⟩
  exact fun h ↦ n (mem_singleton.mp (h.symm ▸ hx : x ∈ ({r} : Finset α)))

theorem N_lt (E : Edges α) (S : Finset α) : N E S < 2 ^ S.card := by
  rw [←card_powerset]
  apply card_lt_card
  refine ⟨filter_subset _ _, fun h ↦ ?_⟩
  have emp := (mem_family.mp (h (empty_mem_powerset S))).2.1
  exact not_nonempty_empty emp

theorem N_congr (h : ∀ x ∈ S, ∀ y ∈ S, adj E x y ↔ adj F x y) :
    N E S = N F S := by
  suffices he : family E S = family F S by rw [N, N, he]
  ext t
  simp only [mem_family]
  exact and_congr_right fun s ↦ conn_congr fun _ a _ b ↦ h _ (s a) _ (s b)

theorem N_clip (E : Edges α) (h : T ⊆ S) : N (clip E S) T = N E T :=
  N_congr fun _ a _ b ↦ by simp [h a,h b]

theorem H_clip (E : Edges α) (h : T ⊆ S) (r : α) : H (clip E S) T r = H E T r := by
  have h₁ := N_clip E h
  have h₂ := N_clip E ((erase_subset r T).trans h)
  rw [count_split _ _ r, count_split E _ r, h₂] at h₁
  exact Nat.add_right_cancel h₁

theorem conn_hub (hr : r ∈ S) (u : ∀ z ∈ S, z ≠ r → adj E r z) : Conn E S := by
  apply conn_of_root hr
  intro z hz
  by_cases eq : z = r
  · subst z; exact link_refl _ _ _
  exact (u z hz eq).link hr hz

theorem H_full (hr : r ∉ X) (u : ∀ z ∈ X, adj E r z) :
    H E (insert r X) r = 2 ^ X.card := by
  rw [H_eq E hr, ← card_powerset]
  congr 1
  refine Finset.Subset.antisymm (filter_subset _ _) ?_
  intro t ht
  refine mem_choices.mpr ⟨mem_powerset.mp ht,conn_hub (mem_insert_self ..) ?_⟩
  intro i hi ne
  exact u i (mem_powerset.mp ht ((mem_insert.mp hi).resolve_left ne))

theorem N_free (g : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬adj E x y) : N E S = S.card := by
  symm
  refine card_bij (fun x _ ↦ {x}) ?_ ?_ ?_
  · exact fun x hx ↦ mem_family.mpr ⟨singleton_subset_iff.mpr hx,conn_single E _⟩
  · exact fun _ _ _ _ h ↦ singleton_inj.mp h
  · intro t ht
    obtain ⟨st,ct⟩ := mem_family.mp ht
    obtain ⟨x,hx⟩ := ct.1
    refine ⟨x, st hx, Finset.Subset.antisymm (singleton_subset_iff.mpr hx) ?_⟩
    intro y hy
    apply mem_singleton.mpr
    by_contra ne
    obtain ⟨z,hz,n,e⟩ := ct.has_adj hy hx ne
    exact g y (st hy) z (st hz) n e

theorem N_star (hr : r ∉ X) (u : ∀ z ∈ X, adj E r z)
    (g : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬adj E x y) :
    N E (insert r X) = 2 ^ X.card + X.card := by
  rw [count_split _ _ r, H_full hr u, erase_insert hr, N_free g]

theorem nb_sub (E : Edges α) (X : Finset α) (r : α) : nb E X r ⊆ X :=
  filter_subset _ _

theorem H_deficit (E : Edges α) (hr : r ∉ X) :
    H E (insert r X) r + 2 ^ (X.card - (nb E X r).card) ≤ 2 ^ X.card + 1 := by
  let B := (X \ nb E X r).powerset
  let A := choices E X r
  have inter : A ∩ B ⊆ {∅} := by
    intro t ht
    obtain ⟨a,b⟩ := mem_inter.mp ht
    obtain ⟨s,c⟩ := mem_choices.mp a
    apply mem_singleton.mpr
    by_contra ne
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr ne
    obtain ⟨y,hy,ny,ey⟩ := c.has_adj (mem_insert_self ..) (mem_insert_of_mem hx)
      (fun eq ↦ hr (eq.symm ▸ s hx))
    have yt := (mem_insert.mp hy).resolve_left ny.symm
    exact (mem_sdiff.mp (mem_powerset.mp b yt)).2 (mem_nb.mpr ⟨s yt,ey⟩)
  have sub : A ∪ B ⊆ X.powerset := by
    apply union_subset (filter_subset _ _)
    intro t ht
    exact mem_powerset.mpr ((mem_powerset.mp ht).trans sdiff_subset)
  have cb : B.card = 2 ^ (X.card - (nb E X r).card) := by
    unfold B
    rw [card_powerset, card_sdiff_of_subset (nb_sub _ _ _)]
  rw [H_eq E hr, ← cb, ← card_union_add_card_inter, ← card_powerset]
  exact Nat.add_le_add (card_le_card sub) ((card_le_card inter).trans_eq (card_singleton _))

end Four
