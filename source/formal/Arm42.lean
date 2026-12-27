import Branch42

/-! # In a three-cycle block, the complement of each cycle is one simple arm -/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E C P Q : Edges α} {S : Finset α} {r s x y : α}

/-- Unoriented simple path, specified by its edge set: one connected component,
two degree-one endpoints, and all other vertices of degree two. -/
structure Arm (P : Edges α) (r s : α) : Prop where
  diff : r ≠ s
  left : r ∈ verts P
  right : s ∈ verts P
  conn : Conn P (verts P)
  degree : ∀ x ∈ verts P, (nb P (verts P) x).card = if x ∈ ({r,s} : Finset α) then 1 else 2

theorem nb_compl (a : C ⊆ E) (S : Finset α) (x : α) :
    (nb (E \ C) S x).card = (nb E S x).card - (nb C S x).card := by
  have t : nb (E \ C) S x = nb E S x \ nb C S x := by
    ext z
    simp only [mem_nb,adj,mem_sdiff]
    tauto
  rw [t,card_sdiff_of_subset (nb_mono a S x)]

theorem degree_on_support (g : On E S) (hx : x ∈ verts E) : 0 < (nb E S x).card := by
  obtain ⟨_,e⟩ := endpoint g hx
  exact card_pos.mpr ⟨_,mem_nb.mpr ⟨(edge_info g e).2.1,e⟩⟩

theorem in_support (p : 0 < (nb E S x).card) : x ∈ verts E := by
  obtain ⟨_,h⟩ := card_pos.mp p
  exact end_mem (mem_nb.mp h).2

theorem path_size (g : On P S) (n : r ≠ s) (hr : r ∈ S) (hs : s ∈ S)
    (deg : ∀ x ∈ S, (nb P S x).card = if x ∈ ({r,s} : Finset α) then 1 else 2) :
    P.card + 1 = S.card := by
  have t : S.filter (fun x ↦ x ∈ ({r,s} : Finset α)) = {r,s} := by
    ext i
    have a : ({r,s} : Finset α) ⊆ S := by simp [insert_subset_iff,hr,hs]
    exact mem_filter.trans ⟨fun h ↦ h.2,fun h ↦ ⟨a h,h⟩⟩
  have z (x : α) (hx : x ∈ S) :
      (nb P S x).card + (if x ∈ ({r,s} : Finset α) then 1 else 0) = 2 := by
    rw [deg x hx]
    split <;> rfl
  have h := sum_congr (s₂:=S) rfl z
  rw [sum_add_distrib,degree_sum g,sum_boole,Nat.cast_id,t,card_pair n,sum_const,
    smul_eq_mul] at h
  omega

theorem Ends.no_avoiding (h : Ends E S r s) (p : P ⊆ E)
    (a : (nb P S r).card ≤ 1) : cycles P = ∅ := by
  apply eq_empty_of_forall_notMem
  intro C c
  have z := h.block.must_pass h.graph (by rw [h.three];decide) h.left h.left_degree
    (cycles_mono p c)
  have w := card_le_card (nb_mono (mem_cycles.mp c).1 S r)
  omega

theorem Ends.path (h : Ends E S r s) (p : P ⊆ E)
    (a : (nb P S r).card = 1) (b : (nb P S s).card = 1)
    (i : ∀ x ∈ verts P, x ∉ ({r,s} : Finset α) → (nb P S x).card = 2) :
    Arm P r s := by
  have g := h.graph.mono p
  have hr : r ∈ verts P := in_support (by rw [a];decide : 0 < (nb P S r).card)
  have hs : s ∈ verts P := in_support (by rw [b];decide : 0 < (nb P S s).card)
  have z (x : α) (hx : x ∈ verts P) :
      (nb P (verts P) x).card = if x ∈ ({r,s} : Finset α) then 1 else 2 := by
    rw [←nb_eq_support g]
    split
    · rename_i u
      simp only [mem_insert,mem_singleton] at u
      rcases u with rfl|rfl
      · exact a
      exact b
    exact i x hx (by assumption)
  exact ⟨h.diff,hr,hs,forest_conn g.support (h.no_avoiding p a.le)
    (path_size g.support h.diff hr hs z),z⟩

theorem Ends.arm (h : Ends E S r s) (c : C ∈ cycles E) : Arm (E \ C) r s := by
  have v := (mem_cycles.mp c).1
  have m : D E ≤ 4 := by rw [h.three];decide
  apply h.path sdiff_subset
  · rw [nb_compl v,h.left_degree,h.block.must_pass h.graph m h.left h.left_degree c]
  · rw [nb_compl v,h.right_degree,h.block.must_pass h.graph m h.right h.right_degree c]
  intro x hx i
  have u := degree_on_support (h.graph.mono (sdiff_subset : E \ C ⊆ E)) hx
  have a := h.graph.verts_sub (show x ∈ verts E from in_support
    (u.trans_le (card_le_card (nb_mono sdiff_subset S x))))
  rw [nb_compl v,h.degree x a,if_neg i] at u ⊢
  by_cases n : x ∈ verts C
  · obtain ⟨_,e⟩ := endpoint (h.graph.mono v) n
    rw [(mem_cycles.mp c).2.degree (h.graph.mono v) e] at u
    omega
  have z : (nb C S x).card = 0 := Nat.eq_zero_of_not_pos (fun d ↦ n (in_support d))
  omega

end Four
