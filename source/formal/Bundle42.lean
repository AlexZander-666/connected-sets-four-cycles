import Cuts42
import Tree42

/-!
# Graphs whose only possible cut is the specified root

Throughout this file X omits the root r. Splitting off a component of X gives
a block and a smaller graph with the same no-other-cut condition.
-/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E F : Edges α} {A B S X Y Z : Finset α} {r x y : α}

structure Bundle (E : Edges α) (r : α) (X : Finset α) : Prop where
  fresh : r ∉ X
  graph : On E (insert r X)
  conn : Conn E (insert r X)
  other : ∀ x ∈ X, Conn E ((insert r X).erase x)

theorem Best.bundle (h : Best E S) (k : Cut E S r) : Bundle E r (S.erase r) := by
  refine ⟨notMem_erase r S,?_,?_,?_⟩
  · rw [insert_erase k.1];exact h.graph
  · rw [insert_erase k.1];exact h.conn
  intro x hx
  rw [insert_erase k.1]
  exact by_contra fun n ↦ (mem_erase.mp hx).1 (h.cut_unique ⟨(mem_erase.mp hx).2,n⟩ k)

theorem Bundle.block (h : Bundle E r X) (c : Conn E X) : Block E (insert r X) := by
  refine ⟨h.conn,?_⟩
  intro x hx
  rcases mem_insert.mp hx with e|xX
  · subst x; rwa [erase_insert h.fresh]
  exact h.other x xX

theorem nb_trim (g : On E (insert r X)) : nb E (insert r X) r = nb E X r := by
  ext x
  simp only [mem_nb,mem_insert]
  exact ⟨fun h ↦ ⟨h.1.resolve_left (edge_info g h.2).2.2.symm,h.2⟩,
    fun h ↦ ⟨Or.inr h.1,h.2⟩⟩

theorem Bundle.neighbor (h : Bundle E r X) (p : X.Nonempty) : (nb E X r).Nonempty := by
  obtain ⟨x,hx⟩ := p
  obtain ⟨y,hy,ny,e⟩ := h.conn.has_adj (mem_insert_self ..) (mem_insert_of_mem hx)
    (fun q ↦ h.fresh (q ▸ hx))
  exact ⟨y,mem_nb.mpr ⟨(mem_insert.mp hy).resolve_left ny.symm,e⟩⟩

theorem Bundle.degree_min (h : Bundle E r X) (p : 2 ≤ X.card) : 2 ≤ (nb E X r).card := by
  obtain ⟨x,a⟩ := h.neighbor (card_pos.mp (by omega))
  obtain ⟨hx,_⟩ := mem_nb.mp a
  obtain ⟨y,hy,n⟩ := exists_mem_ne p x
  have u : r ∈ (insert r X).erase x := mem_erase.mpr
    ⟨fun e ↦ h.fresh (e ▸ hx),mem_insert_self ..⟩
  have v : y ∈ (insert r X).erase x := mem_erase.mpr ⟨n,mem_insert_of_mem hy⟩
  obtain ⟨z,hz,nz,e⟩ := (h.other x hx).has_adj u v (fun e ↦ h.fresh (e ▸ hy))
  have t := (mem_insert.mp (mem_erase.mp hz).2).resolve_left nz.symm
  exact one_lt_card.mpr ⟨z,mem_nb.mpr ⟨t,e⟩,x,a,(mem_erase.mp hz).1⟩

theorem H_neighbors (E : Edges α) (hr : r ∉ X) :
    2 ^ (nb E X r).card ≤ H E (insert r X) r := by
  rw [H_eq E hr,←card_powerset]
  apply card_le_card
  intro t ht
  have s := mem_powerset.mp ht
  refine mem_choices.mpr ⟨s.trans (nb_sub ..),conn_hub (mem_insert_self ..) ?_⟩
  intro v hv n
  exact (mem_nb.mp (s ((mem_insert.mp hv).resolve_left n))).2

theorem On.small_acyclic (g : On E S) (p : S.card ≤ 2) : cycles E = ∅ := by
  apply eq_empty_of_forall_notMem
  intro C h
  obtain ⟨s,c⟩ := mem_cycles.mp h
  obtain ⟨e,he⟩ := c.ne
  obtain ⟨x,hx,y,_,_,rfl⟩ := (g.mono s) e he
  have sub : nb C S x ⊆ S.erase x := by
    intro z hz
    obtain ⟨a,b⟩ := mem_nb.mp hz
    exact mem_erase.mpr ⟨(edge_info (g.mono s) b).2.2.symm,a⟩
  have v := card_le_card sub
  rw [c.degree (g.mono s) he,card_erase_of_mem hx] at v
  omega

theorem Bundle.four_choices (h : Bundle E r X) (p : 0 < D E) : 4 ≤ H E (insert r X) r := by
  have size : 2 ≤ X.card := by
    by_contra! k
    have a := h.graph.small_acyclic (by rw [card_insert_of_notMem h.fresh];omega)
    simp [D,a] at p
  have pow := Nat.pow_le_pow_right (show (0:ℕ)<2 by decide) (h.degree_min size)
  exact pow.trans (H_neighbors E h.fresh)

theorem Bundle.take (h : Bundle E r (X ∪ Y)) (j : Join E (insert r X) (insert r Y) r) :
    Bundle (clip E (insert r X)) r X := by
  have fresh : r ∉ X := fun a ↦ h.fresh (mem_union_left _ a)
  have cov : insert r X ∪ insert r Y = insert r (X ∪ Y) := by
    ext i; simp only [mem_union,mem_insert]; tauto
  refine ⟨fresh,h.graph.restrict _,(conn_clip E Subset.rfl).mpr
    (j.connected_left (by rw [cov];exact h.conn)),?_⟩
  intro x hx
  have n : r ≠ x := fun eq ↦ fresh (eq ▸ hx)
  have step := j.small (erase_subset x _) (erase_subset x _)
    (mem_erase.mpr ⟨n,j.left⟩) (mem_erase.mpr ⟨n,j.right⟩)
  apply (conn_clip E (erase_subset x _)).mpr
  apply step.connected_left
  rw [← erase_union_distrib,cov]
  exact h.other x (mem_union_left Y hx)

theorem common_root_union (r : α) (X Y : Finset α) :
    insert r X ∪ insert r Y = insert r (X ∪ Y) := by
  ext i; simp only [mem_insert,mem_union]; tauto

theorem common_root_meet (r : α) (d : Disjoint X Y) :
    insert r X ∩ insert r Y = {r} := by
  ext i
  simp only [mem_inter,mem_insert,mem_singleton]
  have k : i ∈ X → i ∈ Y → False := fun a ↦ disjoint_left.mp d a
  tauto

theorem Bundle.peel (_h : Bundle E r X) (n : X.Nonempty) :
    ∃ A B, X = A ∪ B ∧ Disjoint A B ∧ Conn E A ∧ Join E (insert r A) (insert r B) r := by
  obtain ⟨u,hu⟩ := n
  let A := comp E X u
  let B := X \ A
  have d : Apart E A B := by
    refine ⟨disjoint_left.mpr fun _ a b ↦ (mem_sdiff.mp b).2 a,?_⟩
    intro i hi j hj ij
    exact (mem_sdiff.mp hj).2 (comp_closed hi (mem_sdiff.mp hj).1 ij)
  exact ⟨A,B,(union_sdiff_of_subset (comp_sub ..)).symm,d.1,comp_conn E hu,d.join r⟩

theorem eq_empty_edges (g : On E {r}) : E = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨x,hx,y,hy,n,_⟩ := g e he
  exact n ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)

end Four
