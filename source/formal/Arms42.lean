import Arm42

/-! # The three simple arms cover the block without overlapping internally -/
open Finset
open scoped Classical symmDiff
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E A B C P Q : Edges α} {S : Finset α} {r s x y : α}

theorem Ends.edge_cycle (h : Ends E S r s) {e : Finset α} (u : e ∈ E) :
    ∃ A ∈ cycles E, e ∈ A := by
  obtain ⟨x,hx,y,hy,n,rfl⟩ := h.graph e u
  have p : 2 ≤ (nb E S x).card := by rw [h.degree x hx];split <;> decide
  obtain ⟨z,hz,t⟩ := exists_mem_ne p y
  obtain ⟨a,b⟩ := mem_nb.mp hz
  have c := (h.block.2 x hx).2 y (mem_erase.mpr ⟨n.symm,hy⟩) z
    (mem_erase.mpr ⟨(edge_info h.graph b).2.2.symm,a⟩)
  obtain ⟨F,f,g⟩ := cycle_pair h.graph u b t.symm c
  exact ⟨F,f,(mem_nb.mp (show y ∈ nb F S x by rw [g]; simp)).2⟩

theorem Ends.common (h : Ends E S r s) (a : A ∈ cycles E) (b : B ∈ cycles E) :
    ∃ e ∈ A, e ∈ B := by
  have m : D E ≤ 4 := by rw [h.three];decide
  have l := card_le_card (union_subset (nb_mono (mem_cycles.mp a).1 S r)
    (nb_mono (mem_cycles.mp b).1 S r))
  rw [h.left_degree] at l
  have v := card_union_add_card_inter (nb A S r) (nb B S r)
  rw [h.block.must_pass h.graph m h.left h.left_degree a,
    h.block.must_pass h.graph m h.left h.left_degree b] at v
  obtain ⟨_,u⟩ := card_pos.mp (show 0 < (nb A S r ∩ nb B S r).card by omega)
  exact ⟨_,(mem_nb.mp (mem_inter.mp u).1).2,(mem_nb.mp (mem_inter.mp u).2).2⟩

theorem Ends.third_sub (h : Ends E S r s) (a : A ∈ cycles E) (b : B ∈ cycles E)
    (n : A ≠ B) (enum : ∀ W ∈ cycles E, W = A ∨ W = B ∨ W = C) :
    C ⊆ A ∆ B := by
  obtain ⟨u,p⟩ := mem_cycles.mp a
  obtain ⟨v,q⟩ := mem_cycles.mp b
  obtain ⟨W,w⟩ := xor_cycle p.even q.even n
  have t := (mem_cycles.mp w).1
  obtain ⟨e,ea,eb⟩ := h.common a b
  have z : e ∉ A ∆ B := by simp [Finset.symmDiff_def,ea,eb]
  rcases enum W (cycles_mono (xor_sub u v) w) with i|i|i
  · exact (z (t (i ▸ ea))).elim
  · exact (z (t (i ▸ eb))).elim
  rwa [i] at t

theorem Ends.partition (h : Ends E S r s) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (eq : cycles E = {A,B,C}) :
    (E \ A) ∪ (E \ B) ∪ (E \ C) = E ∧ Disjoint (E \ A) (E \ B) ∧
      Disjoint (E \ A) (E \ C) ∧ Disjoint (E \ B) (E \ C) := by
  have a : A ∈ cycles E := by rw [eq];simp
  have b : B ∈ cycles E := by rw [eq];simp
  have c : C ∈ cycles E := by rw [eq];simp
  have t (W : Edges α) (w : W ∈ cycles E) : W = A ∨ W = B ∨ W = C := by
    simpa only [eq,mem_insert,mem_singleton] using w
  have pc := h.third_sub a b ab t
  have pb : B ⊆ A ∆ C := h.third_sub a c ac (by intro W w; have := t W w; tauto)
  have pa : A ⊆ B ∆ C := h.third_sub b c bc (by intro W w; have := t W w; tauto)
  have cov {e : Finset α} (u : e ∈ E) : e ∈ A ∨ e ∈ B ∨ e ∈ C := by
    obtain ⟨W,w,ew⟩ := h.edge_cycle u
    rcases t W w with rfl|rfl|rfl <;> tauto
  refine ⟨?_,disjoint_left.mpr ?_,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  · ext e
    simp only [mem_union,mem_sdiff]
    have aux : e ∈ C → e ∈ A ∆ B := fun q ↦ pc q
    simp only [Finset.symmDiff_def,mem_union,mem_sdiff] at aux
    tauto
  · intro e x y
    obtain ⟨u,v⟩ := mem_sdiff.mp x
    have j := (mem_sdiff.mp y).2
    have z := pc (((cov u).resolve_left v).resolve_left j)
    simp [Finset.symmDiff_def,v,j] at z
  · intro e x y
    obtain ⟨u,v⟩ := mem_sdiff.mp x
    have j := (mem_sdiff.mp y).2
    have z := pb (((cov u).resolve_left v).resolve_right j)
    simp [Finset.symmDiff_def,v,j] at z
  intro e x y
  obtain ⟨u,v⟩ := mem_sdiff.mp x
  have j := (mem_sdiff.mp y).2
  have z := pa ((cov u).resolve_right (not_or.mpr ⟨v,j⟩))
  simp [Finset.symmDiff_def,v,j] at z

theorem Ends.meet (h : Ends E S r s) (a : Arm P r s) (b : Arm Q r s)
    (u : P ⊆ E) (v : Q ⊆ E) (d : Disjoint P Q) :
    verts P ∩ verts Q = {r,s} := by
  ext x
  rw [mem_inter]
  constructor
  · rintro ⟨i,j⟩
    by_contra z
    have g := h.graph.mono u
    have p : nb P S x = nb E S x := by
      refine eq_of_subset_of_card_le (nb_mono u S x) ?_
      rw [h.degree x (g.verts_sub i),nb_eq_support g,a.degree x i,if_neg z,if_neg z]
    obtain ⟨y,e⟩ := endpoint (h.graph.mono v) j
    have q : y ∈ nb P S x := by rw [p];exact mem_nb.mpr ⟨(edge_info h.graph (v e)).2.1,v e⟩
    exact disjoint_left.mp d (mem_nb.mp q).2 e
  intro u
  simp only [mem_insert,mem_singleton] at u
  rcases u with rfl|rfl
  · exact ⟨a.left,b.left⟩
  exact ⟨a.right,b.right⟩

end Four
