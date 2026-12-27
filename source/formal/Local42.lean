import Atom42

/-!
# The local weighted upper bound and its equality implications

This version handles the single cycle and the theta at the same time. It applies
to any rooted block with at most four cycles. No arm-length cutoff is assumed.
-/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E : Edges α} {S X : Finset α} {r w : α} {q : ℕ}

theorem small_star (p : X.card ≤ 2) (c : Conn E X) (hw : w ∈ X) : Star E X w := by
  have le : (X.erase w).card ≤ 1 := by rw [card_erase_of_mem hw]; omega
  have uniq := card_le_one.mp le
  refine ⟨hw,?_,?_⟩
  · intro x hx ne
    obtain ⟨y,hy,n,e⟩ := c.has_adj hw hx ne.symm
    have eq := uniq y (mem_erase.mpr ⟨n.symm,hy⟩) x (mem_erase.mpr ⟨ne,hx⟩)
    exact eq ▸ e
  · intro x hx nx y hy ny n _
    exact n (uniq x (mem_erase.mpr ⟨nx,hx⟩) y (mem_erase.mpr ⟨ny,hy⟩))

theorem Star.unclip (s : Star (clip E X) X w) : Star E X w := by
  exact ⟨s.1,fun _ h n ↦ (adj_clip.mp (s.2.1 _ h n)).1,
    fun i hi a j hj b n e ↦ s.2.2 i hi a j hj b n (adj_clip.mpr ⟨e,hi,hj⟩)⟩

theorem Bundle.singleton (h : Bundle E r X) (c : Conn E X) (p : X.card = 1) :
    Atom E r X .leaf := by
  obtain ⟨w,hw⟩ := c.1
  have k := card_pos.mpr (h.neighbor c.1)
  have eq := eq_of_subset_of_card_le (nb_sub E X r) (by omega)
  exact ⟨h.fresh,h.graph,p,w,small_star (by omega) c hw,eq⟩

theorem Bundle.pair (h : Bundle E r X) (c : Conn E X) (p : X.card = 2) :
    Atom E r X .triangle := by
  obtain ⟨w,hw⟩ := c.1
  have k := h.degree_min p.ge
  have eq := eq_of_subset_of_card_le (nb_sub E X r) (by omega)
  exact ⟨h.fresh,h.graph,p,w,small_star p.le c hw,eq⟩

theorem Bundle.star_case (h : Bundle E r X) (c : Conn E X) (m : D E ≤ 4)
    (d : (nb E X r).card = 3) (t : Star E X w) :
    ∃ k, Atom E r X k := by
  have k := degree_le h.graph (h.block c) m (mem_insert_of_mem t.1)
  have s : X.erase w ⊆ nb E (insert r X) w := by
    intro z hz
    obtain ⟨n,a⟩ := mem_erase.mp hz
    exact mem_nb.mpr ⟨mem_insert_of_mem a,t.2.1 _ a n⟩
  have u := card_le_card s
  rw [card_erase_of_mem t.1] at u
  have v := card_le_card (nb_sub E X r)
  by_cases p : X.card = 3
  · exact ⟨.diamond,h.fresh,h.graph,p,w,t,
      eq_of_subset_of_card_le (nb_sub E X r) (by simp [p,d])⟩
  have size : X.card = 4 := by omega
  have e := eq_of_subset_of_card_le s (by rw [card_erase_of_mem t.1];omega)
  have miss : ¬adj E r w := by
    intro a
    have q := mem_nb.mpr ⟨(mem_insert_self r X),a.flip⟩
    rw [← e] at q
    exact h.fresh (mem_erase.mp q).2
  have sub : nb E X r ⊆ X.erase w := by
    intro i hi
    obtain ⟨ix,ai⟩ := mem_nb.mp hi
    exact mem_erase.mpr ⟨fun eq ↦ miss (eq ▸ ai),ix⟩
  exact ⟨.bipartite,h.fresh,h.graph,size,w,t,eq_of_subset_of_card_le sub
    (by rw [if_pos rfl,card_erase_of_mem t.1];omega)⟩

def score (E : Edges α) (r : α) (X : Finset α) (q : ℕ) :=
  q * H E (insert r X) r + N E X

def cap (E : Edges α) (X : Finset α) (q : ℕ) :=
  q * 2 ^ X.card + X.card + D E

theorem local_bound (h : Bundle E r X) (c : Conn E X) (m : D E ≤ 4)
    (cost : 4 ≤ q ∨ D E = 0) :
    score E r X q ≤ cap E X q ∧
    (score E r X q = cap E X q → ∃ k, Atom E r X k) := by
  have basic (k : Kind) (p : Atom E r X k) (z : k = .leaf ∨ k = .triangle) :
      score E r X q = cap E X q := by
    unfold score cap
    rw [p.size,p.through,p.avoid,p.cycle_count]
    rcases z with rfl | rfl <;> simp [Kind.inc,Kind.exc,Kind.size,Kind.cy]
  have size := card_pos.mpr c.1
  by_cases a : X.card = 1
  · have t := h.singleton c a
    exact ⟨(basic _ t (Or.inl rfl)).le, fun _ ↦ ⟨_,t⟩⟩
  by_cases b : X.card = 2
  · have t := h.pair c b
    exact ⟨(basic _ t (Or.inr rfl)).le, fun _ ↦ ⟨_,t⟩⟩
  have p : 3 ≤ X.card := by omega
  have block := h.block c
  have dl := h.degree_min (by omega)
  have dh := degree_le h.graph block m (mem_insert_self ..)
  have ge := choose_le h.graph (mem_insert_self ..) (block.2 r (mem_insert_self ..))
  rw [nb_trim h.graph] at dh ge
  have dp : 1 ≤ D E := (Nat.choose_le_choose 2 dl).trans ge
  have q4 : 4 ≤ q := by omega
  have defic := H_deficit E h.fresh
  unfold score cap
  rcases (show (nb E X r).card = 2 ∨ (nb E X r).card = 3 by omega) with k|k
  · rw [k] at defic
    have t := degree_two p q4 dp defic (N_lt E X)
    exact ⟨t.le,fun e ↦ (t.ne e).elim⟩
  rw [k] at defic
  have full := (congrArg card (nb_trim h.graph)).trans k
  have d := block_three h.graph block m (mem_insert_self ..) full
  have ac := erase_free h.graph block m (mem_insert_self ..) full
  rw [erase_insert h.fresh] at ac
  have t := tree_bound (h.graph.restrict X) ((conn_clip E Subset.rfl).mpr c) p ac
  rw [N_clip _ Subset.rfl] at t
  rw [d]
  have hh := degree_three p q4 defic t.1
  refine ⟨hh.1,fun e ↦ ?_⟩
  obtain ⟨w,sw⟩ := t.2 (hh.2 e).1
  exact h.star_case c m k sw.unclip

end Four
