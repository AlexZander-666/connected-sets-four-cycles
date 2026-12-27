import Decompose42

/-! # Public entry point. Quantifiers are on the original graph, with arbitrary labeling.

There is no assumption of a cut, block structure or an optimal graph in these statements.
-/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]

theorem maximum (S : Finset α) (n : 6 ≤ S.card) :
    IsGreatest {k : ℕ | ∃ E, On E S ∧ Conn E S ∧
      (E.powerset.filter IsSimpleCycle).card = 4 ∧
      (S.powerset.filter (Conn E)).card = k} (2 ^ (S.card - 1) + S.card + 3) := by
  constructor
  · obtain ⟨E,⟨g,c,q⟩,v⟩ := (attained S).mpr n
    exact ⟨E,g,c,q,v⟩
  rintro _ ⟨E,g,c,q,rfl⟩
  exact (exact_maximum S).2.1 E ⟨g,c,q⟩

/-- No quotient by vertex labels is used for counting connected vertex sets.
The isomorphism condition here is only for comparing the resulting graphs. -/
theorem problem42 (n : ℕ) :
    let V := (univ : Finset (Fin n))
    let good := fun E : Edges (Fin n) ↦ On E V ∧ Conn E V ∧
      (E.powerset.filter IsSimpleCycle).card = 4
    let number := fun E : Edges (Fin n) ↦ (V.powerset.filter (Conn E)).card
    ((∃ E, good E) ↔ 6 ≤ n) ∧
    (∀ E, good E ↔ Pieces E V 4 0 ∨ Pieces E V 1 1) ∧
    (∀ E, good E → number E ≤ 2 ^ (n - 1) + n + 3) ∧
    ((∃ E, good E ∧ number E = 2 ^ (n - 1) + n + 3) ↔ 6 ≤ n) ∧
    (∀ E, (good E ∧ number E = 2 ^ (n - 1) + n + 3) ↔ ∃! k, Realizes E V k) ∧
    (∀ k, (∃ E, Realizes E V k) ↔
      match k with
      | .diamond => 6 ≤ n
      | .exceptional => n = 7
      | .cactus => 9 ≤ n) ∧
    (∀ E F i j, Realizes E V i → Realizes F V j →
      ((∃ σ : ↥V ≃ ↥V, ∀ x y : V, adj E x y ↔ adj F (σ x) (σ y)) ↔ i = j)) ∧
    (labels n).card = (if n < 6 then 0 else if n = 7 ∨ 9 ≤ n then 2 else 1) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := complete n
  refine ⟨a,fun _ ↦ full_decomposition,b,c,d,fun k ↦ ?_,f,g⟩
  rw [e,mem_labels]
  cases k <;> rfl

end Four
