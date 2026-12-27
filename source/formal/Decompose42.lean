import PathCount42

/-! # Decomposition of every connected four-cycle graph

Binary gluing identifies exactly one vertex, chosen independently at each step.
No common root, optimality, cycle rank or limit on the number of bridges is assumed.
The two indices count simple-cycle blocks and theta blocks.
-/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E L R : Edges α} {S A B : Finset α} {r : α} {i j : ℕ}

inductive Pieces : Edges α → Finset α → ℕ → ℕ → Prop where
  | edge {E : Edges α} {S : Finset α} (g : On E S) (c : Conn E S) (p : S.card = 2) : Pieces E S 0 0
  | ring {E : Edges α} {S : Finset α} (g : On E S) (support : verts E = S) (a : IsSimpleCycle E) : Pieces E S 1 0
  | theta {E : Edges α} {S : Finset α} (a : Theta E S) : Pieces E S 0 1
  | glue {L R : Edges α} {A B : Finset α} {i j k l : ℕ} {r : α}
      (a : Pieces L A i j) (b : Pieces R B k l) (h : A ∩ B = {r}) :
      Pieces (L ∪ R) (A ∪ B) (i + k) (j + l)

theorem IsSimpleCycle.count (a : IsSimpleCycle E) (g : On E S) : D E = 1 := by
  have p := (circuit_iff_simple g).mpr a
  apply card_eq_one.mpr
  refine ⟨E,eq_singleton_iff_unique_mem.mpr ⟨mem_cycles.mpr ⟨Subset.rfl,p⟩,?_⟩⟩
  intro C h
  obtain ⟨s,b⟩ := mem_cycles.mp h
  exact p.min C s b.ne b.even

theorem Pieces.count (p : Pieces E S i j) : On E S ∧ Conn E S ∧ D E = i + 3 * j := by
  induction p with
  | edge g c v => exact ⟨g,c,by simp [D,g.small_acyclic v.le]⟩
  | ring g t a => exact ⟨g,by rw [←t];exact a.1,a.count g⟩
  | theta h =>
    obtain ⟨_,_,_,_,_,a⟩ := h
    exact a.count
  | glue _ _ e p q =>
    refine ⟨p.1.union q.1,union_conn p.2.1 q.2.1 e,?_⟩
    rw [union_D p.1 q.1 e,p.2.2,q.2.2]
    omega

theorem Pieces.join_counts {k l : ℕ} (a : Pieces L A i j) (b : Pieces R B k l)
    (v : A ∩ B = {r}) :
    H (L ∪ R) (A ∪ B) r = H L A r * H R B r ∧
    N (L ∪ R) ((A ∪ B).erase r) = N L (A.erase r) + N R (B.erase r) ∧
    N (L ∪ R) (A ∪ B) = H L A r * H R B r + (N L (A.erase r) + N R (B.erase r)) := by
  have h := union_H a.count.1 b.count.1 v
  have m := union_N a.count.1 b.count.1 v
  have u := count_split (L ∪ R) (A ∪ B) r
  exact ⟨h,by omega,m⟩

theorem Block.pieces (b : Block E S) (g : On E S) (n : 2 ≤ S.card) (m : D E ≤ 4) :
    ∃ i j, Pieces E S i j := by
  by_cases p : S.card = 2
  · exact ⟨_,_,.edge g b.1 p⟩
  by_cases t : D E = 3
  · exact ⟨_,_,.theta (b.theta g t)⟩
  have d (x : α) (hx : x ∈ S) : (nb E S x).card = 2 := by
    have a := b.min_degree g (by omega) hx
    have v := degree_le g b m hx
    by_contra z
    exact t (block_three g b m hx (by omega))
  have full : verts E = S := by
    apply Finset.Subset.antisymm g.verts_sub
    intro x hx
    exact in_support (show 0 < (nb E S x).card by rw [d x hx];decide)
  exact ⟨_,_,.ring g full (by rw [IsSimpleCycle,full];exact ⟨b.1,d⟩)⟩

theorem decompose (g : On E S) (c : Conn E S) (n : 2 ≤ S.card) (m : D E ≤ 4) :
    ∃ i j, Pieces E S i j := by
  induction S using Finset.strongInductionOn generalizing E with
  | _ S ih =>
    by_cases b : Block E S
    · exact b.pieces g n m
    have cut : ∃ r, Cut E S r := by
      by_contra! h
      exact b ⟨c,fun r hr ↦ by_contra fun p ↦ h r ⟨hr,p⟩⟩
    obtain ⟨r,k⟩ := cut
    obtain ⟨x,hx,nx⟩ := exists_mem_ne n r
    obtain ⟨X,a,u⟩ := k.other hx nx
    obtain ⟨y,hy⟩ := a.conn.1
    have left : S \ X ⊂ S := ⟨sdiff_subset,
      fun e ↦ (mem_sdiff.mp (e (a.ins hy))).2 hy⟩
    have right : insert r X ⊂ S := ⟨insert_subset k.1 a.ins,
      fun e ↦ u ((mem_insert.mp (e hx)).resolve_left nx)⟩
    have l : 2 ≤ (S \ X).card := one_lt_card.mpr ⟨x,mem_sdiff.mpr ⟨hx,u⟩,r,a.rest,nx⟩
    have w : 2 ≤ (insert r X).card :=
      one_lt_card.mpr ⟨y,mem_insert_of_mem hy,r,mem_insert_self ..,(mem_erase.mp (a.sub hy)).1⟩
    have ge : On E (S \ X ∪ insert r X) := by rw [a.cover];exact g
    have z := a.join.cycles ge
    obtain ⟨i,j,p⟩ := ih _ left (g.restrict _) ((conn_clip _ Subset.rfl).mpr
      (a.join.connected_left (by rw [a.cover];exact c))) l (by omega)
    obtain ⟨i',j',q⟩ := ih _ right (g.restrict _)
      ((conn_clip _ Subset.rfl).mpr (a.with_root c)) w (by omega)
    have t := Pieces.glue p q a.join.1
    rw [a.join.edge_cover ge,a.cover] at t
    exact ⟨_,_,t⟩

/-- An exact equivalence before any extremal reduction. -/
theorem full_decomposition :
    FourCycles E S ↔ Pieces E S 4 0 ∨ Pieces E S 1 1 := by
  constructor
  · intro h
    have a := legal_iff.mpr h
    have v := a.min_order
    obtain ⟨i,j,p⟩ := decompose a.graph a.conn (by omega) a.four.le
    have u := p.count.2.2
    rw [a.four] at u
    have q : i = 4 ∧ j = 0 ∨ i = 1 ∧ j = 1 := by omega
    rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl p
    exact Or.inr p
  rintro (h|h) <;> exact legal_iff.mp ⟨h.count.1,h.count.2.1,h.count.2.2⟩

end Four
