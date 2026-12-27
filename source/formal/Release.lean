import FourCycles42
open Finset SimpleGraph Four
open scoped Classical
namespace Article

/-- Statement on numbered simple graphs with the two counts expanded. -/
def Claim : Prop := ∀ n : ℕ,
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
    (labels n).card = (if n < 6 then 0 else if n = 7 ∨ 9 ≤ n then 2 else 1)

theorem verified : Claim := by
    intro n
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

#check Article.verified
#print axioms Article.verified
end Article
