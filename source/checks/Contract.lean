import FourCycles42
open Finset SimpleGraph Four
open scoped Classical
noncomputable section
namespace Readback

/-- Independently expand the domains and the two finite counts at the entry point. -/
theorem stated (n : ℕ) :
    let V := (univ : Finset (Fin n))
    let num := fun G : SimpleGraph (Fin n) ↦
      (V.powerset.filter fun S : Finset (Fin n) ↦ (G.induce (↑S : Set (Fin n))).Connected).card
    let ok := fun G : SimpleGraph (Fin n) ↦ G.Connected ∧
      (univ.filter fun R : Edges (Fin n) ↦ ∃ a, ∃ w : G.Walk a a,
        w.IsCycle ∧ 3 ≤ w.length ∧ code w.toSubgraph.spanningCoe = R).card = 4
    ((∃ G, ok G) ↔ 6 ≤ n) ∧
    (∀ G, ok G ↔ Pieces (code G) V 4 0 ∨ Pieces (code G) V 1 1) ∧
    (∀ G, ok G → num G ≤ 2 ^ (n - 1) + n + 3) ∧
    ((∃ G, ok G ∧ num G = 2 ^ (n - 1) + n + 3) ↔ 6 ≤ n) ∧
    (∀ G, (ok G ∧ num G = 2 ^ (n - 1) + n + 3) ↔
      ∃! k, ∃ r ∈ V, Pack r (code G) (V.erase r) (Model.parts V.card k)) ∧
    (∀ k, (∃ G, Realizes (code G) V k) ↔ k ∈ labels n) ∧
    (∀ k, k ∈ labels n ↔
      match k with
      | .diamond => 6 ≤ n
      | .exceptional => n = 7
      | .cactus => 9 ≤ n) ∧
    (∀ G H i j, Realizes (code G) V i → Realizes (code H) V j →
      (Nonempty (G ≃g H) ↔ i = j)) ∧
    (labels n).card = (if n < 6 then 0 else if n = 7 ∨ 9 ≤ n then 2 else 1) :=
  by
    have walks (G : SimpleGraph (Fin n)) : tours G =
        (univ.filter fun R : Edges (Fin n) ↦ ∃ a, ∃ w : G.Walk a a,
          w.IsCycle ∧ 3 ≤ w.length ∧ code w.toSubgraph.spanningCoe = R) := by
      ext R
      simp only [tours, mem_filter, Traces]
    have sets (G : SimpleGraph (Fin n)) : connectedSets G =
        ((univ : Finset (Fin n)).powerset.filter fun S : Finset (Fin n) ↦
          (G.induce (↑S : Set (Fin n))).Connected) := by
      ext S
      simp only [connectedSets, mem_filter]
    simp only [← walks, ← sets]
    obtain ⟨a,b,c,d,e,f,g,h,i⟩ := Four.solution n
    refine ⟨a,b,c,d,e,f,?_,h,i⟩
    intro k
    rw [g k]
    cases k <;> rfl

theorem no_order_five :
    ¬∃ G : SimpleGraph (Fin 5), G.Connected ∧ (tours G).card = 4 :=
  fun h ↦ (by decide : ¬ 6 ≤ 5) ((Four.solution 5).1.mp h)

theorem sharp_six : ∃ G : SimpleGraph (Fin 6), G.Connected ∧ (tours G).card = 4 ∧
    (connectedSets G).card = 41 := by
  obtain ⟨G,⟨c,u⟩,e⟩ := (Four.solution 6).2.2.2.1.mpr (by decide)
  exact ⟨G,c,u,e⟩

theorem distinct_seven :
    ∃ G H : SimpleGraph (Fin 7), G.Connected ∧ H.Connected ∧
      (tours G).card = 4 ∧ (tours H).card = 4 ∧ (connectedSets G).card = 74 ∧
      (connectedSets H).card = 74 ∧ ¬ Nonempty (G ≃g H) := by
  obtain ⟨_,_,_,_,w,r,v,i,_⟩ := Four.solution 7
  obtain ⟨G,g⟩ := (r .diamond).mpr ((v .diamond).mpr (by decide))
  obtain ⟨H,h⟩ := (r .exceptional).mpr ((v .exceptional).mpr (by decide))
  have one := (w G).mpr ⟨_,g,fun _ u ↦ (i G G _ _ u g).mp ⟨SimpleGraph.Iso.refl⟩⟩
  have two := (w H).mpr ⟨_,h,fun _ u ↦ (i H H _ _ u h).mp ⟨SimpleGraph.Iso.refl⟩⟩
  exact ⟨G,H,one.1.1,two.1.1,one.1.2,two.1.2,one.2,two.2,
    fun q ↦ (by decide : Model.diamond ≠ .exceptional) ((i _ _ _ _ g h).mp q)⟩

theorem label_edges :
    (labels 6).card = 1 ∧ (labels 7).card = 2 ∧ (labels 8).card = 1 ∧
    (labels 9).card = 2 := by simp [label_count]

#print axioms Readback.stated
#print axioms Readback.no_order_five
#print axioms Readback.sharp_six
#print axioms Readback.distinct_seven
#print axioms Readback.label_edges
end Readback
