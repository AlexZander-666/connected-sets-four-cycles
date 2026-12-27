import Invariant42

/-! # Uniqueness within each model and separation of all distinct models -/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : Edges α} {F : Edges β} {X S : Finset α} {T : Finset β} {r : α}
  {ks : List Kind} {i j : Model}

theorem Pack.all_adj (p : Pack r E X ks) (q : Kind.bipartite ∉ ks) :
    ∀ x ∈ X, adj E r x := by
  induction p with
  | nil => simp
  | @cons L R A B k l a t d ih =>
    have u : k ≠ .bipartite := fun e ↦ q (List.mem_cons.mpr (.inl e.symm))
    obtain ⟨_,_,e⟩ := a.shape
    rw [if_neg u] at e
    intro x hx
    rcases mem_union.mp hx with v|v
    · exact mem_union_left _ (mem_nb.mp (show x ∈ nb L A r by rwa [e])).2
    exact mem_union_right _ (ih (fun w ↦ q (List.mem_cons.mpr (.inr w))) _ v)

theorem Pack.seven_no_hub (p : Pack r E X seven) : ¬HasHub E (insert r X) := by
  cases p with
  | @cons L R A B _ _ a t d =>
    obtain ⟨w,h,e⟩ := a.shape
    rw [if_pos rfl] at e
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < B.card by rw [t.weight];decide)
    have u : w ≠ r := fun q ↦ a.fresh (q ▸ h.1)
    have z : v ≠ r := fun q ↦ t.fresh (q ▸ hv)
    have j := union_join a.graph t.graph (common_root_meet _ d)
    have wm : w ∈ insert r (A ∪ B) := mem_insert_of_mem (mem_union_left _ h.1)
    have vm : v ∈ insert r (A ∪ B) := mem_insert_of_mem (mem_union_right _ hv)
    rintro ⟨x,hx,g⟩
    rcases mem_insert.mp hx with rfl|hx
    · rcases mem_union.mp (g w wm u) with y|y
      · have q := mem_nb.mpr ⟨h.1,show adj L _ w from y⟩
        rw [e] at q
        exact notMem_erase _ _ q
      obtain ⟨_,m,_⟩ := edge_info t.graph y
      exact disjoint_left.mp d h.1 ((mem_insert.mp m).resolve_left u)
    have xn : x ≠ r := fun q ↦ (mem_union.mp hx).elim
      (fun b ↦ a.fresh (q ▸ b)) (fun b ↦ t.fresh (q ▸ b))
    rcases mem_union.mp hx with b|b
    · have y : v ≠ x := fun q ↦ disjoint_left.mp d b (q ▸ hv)
      exact j.2 x (mem_insert_of_mem b) xn v (mem_insert_of_mem hv) z (g v vm y)
    have y : w ≠ x := fun q ↦ disjoint_left.mp d (q ▸ h.1) b
    exact j.2 w (mem_insert_of_mem h.1) u x (mem_insert_of_mem b) xn (g w wm y).flip

theorem Realizes.hub (a : Realizes E S i) : HasHub E S ↔ i ≠ .exceptional := by
  obtain ⟨r,hr,p⟩ := a
  constructor
  · intro g e
    subst i
    exact p.seven_no_hub (by rwa [insert_erase hr])
  intro e
  have n : Kind.bipartite ∉ Model.parts S.card i := by
    cases i <;> simp [Model.parts,diamonds,flowers] at *
  exact ⟨r,hr,fun x hx q ↦ p.all_adj n x (mem_erase.mpr ⟨q,hx⟩)⟩

theorem Realizes.iso_iff (a : Realizes E S i) (b : Realizes F T j) :
    Isomorphic E S F T ↔ S.card = T.card ∧ i = j := by
  constructor
  · intro h
    obtain ⟨c,e,g⟩ := h.invariants a.legal.graph
    refine ⟨c,?_⟩
    rw [a.edges,b.edges,c] at e
    rw [a.hub,b.hub] at g
    cases i <;> cases j <;> simp at g e ⊢
  rintro ⟨c,rfl⟩
  exact same_model_iso a b c

end Four
