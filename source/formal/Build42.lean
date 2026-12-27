import Tally42

/-! # Realizing every prescribed list on an arbitrary set of the right size -/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {S X Y : Finset α} {r w x y : α} {k : Kind}

def spokes (r : α) (X : Finset α) : Edges α := X.image fun z ↦ {r,z}

theorem spokes_on (h : r ∉ X) (a : r ∈ S) (s : X ⊆ S) : On (spokes r X) S := by
  intro e he
  obtain ⟨z,hz,rfl⟩ := mem_image.mp he
  exact ⟨r,a,z,s hz,fun eq ↦ h (eq ▸ hz),rfl⟩

theorem spoke_adj : adj (spokes r X) r y ↔ y ∈ X := by
  simp [adj,spokes,pair_inj]

theorem spoke_hit (e : adj (spokes r X) x y) : r = x ∨ r = y := by
  obtain ⟨z,_,q⟩ := mem_image.mp e
  have h : r ∈ ({x,y} : Finset α) := q ▸ (show r ∈ ({r,z} : Finset α) by simp)
  simpa using h

theorem make_atom (rX : r ∉ X) (p : X.card = k.size) : ∃ E, Atom E r X k := by
  have c : 0 < X.card := by rw [p]; cases k <;> decide
  obtain ⟨w,hw⟩ := card_pos.mp c
  let Y := if k = .bipartite then X.erase w else X
  have sub : Y ⊆ X := by unfold Y; split; exact erase_subset ..; exact Subset.rfl
  let E := spokes w (X.erase w) ∪ spokes r Y
  have g := spokes_on (notMem_erase w X) hw (erase_subset w X)
  have a := spokes_on (show r ∉ Y from fun i ↦ rX (sub i)) (mem_insert_self r X)
    (sub.trans (subset_insert ..))
  have e : On E (insert r X) := by
    intro t ht
    exact (mem_union.mp ht).elim ((g.widen (subset_insert ..)) t) (a t)
  refine ⟨E,rX,e,p,w,?_,?_⟩
  · refine ⟨hw,?_,?_⟩
    · intro i hi ne
      exact mem_union_left _ (spoke_adj.mpr (mem_erase.mpr ⟨ne,hi⟩))
    · intro i hi ni j hj nj _ q
      rcases mem_union.mp q with z|z
      · exact (spoke_hit z).elim ni.symm nj.symm
      · exact (spoke_hit z).elim (fun t ↦ rX (t ▸ hi)) (fun t ↦ rX (t ▸ hj))
  · change nb E X r = Y
    ext i
    rw [mem_nb]
    refine ⟨fun u ↦ ?_,fun u ↦ ⟨sub u,mem_union_right _ (spoke_adj.mpr u)⟩⟩
    rcases mem_union.mp u.2 with z|z
    · exact (rX (edge_info g z).1).elim
    exact spoke_adj.mp z

theorem build_pack (ks : List Kind) (rx : r ∉ X) (p : X.card = wt ks) :
    ∃ E, Pack r E X ks := by
  induction ks generalizing X with
  | nil =>
    have eq := card_eq_zero.mp (show X.card = 0 by rw [p];rfl)
    subst X
    exact ⟨_,Pack.nil⟩
  | cons k ks ih =>
    rw [show wt (k::ks) = k.size + wt ks by simp [wt]] at p
    obtain ⟨A,a,s⟩ := le_card_iff_exists_subset_card.mp (show k.size ≤ X.card by omega)
    obtain ⟨L,l⟩ := make_atom (r:=r) (fun u ↦ rx (a u)) s
    obtain ⟨R,t⟩ := ih (X:=X \ A) (fun u ↦ rx (mem_sdiff.mp u).1)
      (by rw [card_sdiff_of_subset a];omega)
    have d : Disjoint A (X \ A) := disjoint_left.mpr fun _ u v ↦ (mem_sdiff.mp v).2 u
    have q := Pack.cons l t d
    rw [union_sdiff_of_subset a] at q
    exact ⟨_,q⟩

end Four
