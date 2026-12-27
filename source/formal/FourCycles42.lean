import Rotate42

/-! # All orders, actual graph isomorphisms and the list of model labels

The starting vertex and direction do not occur in the answer; see `same_trace_iff`.
Use `original` for an arbitrary graph and `winner_iso` to identify any two winners.
-/
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Four
variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
  {G : SimpleGraph α} {H : SimpleGraph β} {i j : Model}

def forgetLabel (α : Type*) [Fintype α] : ↥(univ : Finset α) ≃ α :=
  Equiv.subtypeUnivEquiv (fun x ↦ mem_univ x)

theorem ordinary_iso :
    GraphIso (code G) univ (code H) univ ↔ Nonempty (G ≃g H) := by
  unfold GraphIso
  simp only [adj_code]
  constructor
  · rintro ⟨σ,q⟩
    let e := (forgetLabel α).symm.trans (σ.trans (forgetLabel β))
    exact ⟨⟨e, fun {x y} ↦ (q ⟨x,mem_univ _⟩ ⟨y,mem_univ _⟩).symm⟩⟩
  rintro ⟨e⟩
  exact ⟨(forgetLabel α).trans (e.toEquiv.trans (forgetLabel β).symm),
    fun _ _ ↦ e.map_adj_iff.symm⟩

theorem winner_iso (a : Realizes (code G) univ i) (b : Realizes (code H) univ j) :
    Nonempty (G ≃g H) ↔ Fintype.card α = Fintype.card β ∧ i = j := by
  rw [←ordinary_iso,a.classify b,card_univ,card_univ]

/-- Endpoint with all orders, structural decomposition, exact maximum, attainment,
both implications for equality, a bijective parametrization up to graph isomorphism
and the exact cardinality of the parameter set. -/
theorem solution (n : ℕ) :
    let V := (univ : Finset (Fin n))
    let good := fun G : SimpleGraph (Fin n) ↦ G.Connected ∧ (tours G).card = 4
    ((∃ G, good G) ↔ 6 ≤ n) ∧
    (∀ G, good G ↔ Pieces (code G) V 4 0 ∨ Pieces (code G) V 1 1) ∧
    (∀ G, good G → (connectedSets G).card ≤ 2 ^ (n - 1) + n + 3) ∧
    ((∃ G, good G ∧ (connectedSets G).card = 2 ^ (n - 1) + n + 3) ↔ 6 ≤ n) ∧
    (∀ G, (good G ∧ (connectedSets G).card = 2 ^ (n - 1) + n + 3) ↔
      ∃! k, Realizes (code G) V k) ∧
    (∀ k, (∃ G, Realizes (code G) V k) ↔ k ∈ labels n) ∧
    (∀ k, k ∈ labels n ↔
      match k with
      | .diamond => 6 ≤ n
      | .exceptional => n = 7
      | .cactus => 9 ≤ n) ∧
    (∀ G H i j, Realizes (code G) V i → Realizes (code H) V j →
      (Nonempty (G ≃g H) ↔ i = j)) ∧
    (labels n).card = (if n < 6 then 0 else if n = 7 ∨ 9 ≤ n then 2 else 1) := by
  obtain ⟨a,b,c,d,e,f⟩ := original n
  refine ⟨a,b,c,d,e,f,fun k ↦ ?_,fun _ _ _ _ p q ↦ ?_,label_count n⟩
  · rw [mem_labels];cases k <;> rfl
  simpa only [true_and,eq_self_iff_true] using winner_iso p q

end Four
