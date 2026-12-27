import Walk42

/-! # The original problem stated on Mathlib simple graphs -/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Count the different edge sets traced by closed simple walks of length at least three. -/
def tours (G : SimpleGraph α) : Finset (Edges α) := univ.filter (Traces G)

/-- A subset of the labeled vertex set occurs once exactly when its induced graph is connected. -/
def connectedSets (G : SimpleGraph α) : Finset (Finset α) :=
  univ.powerset.filter fun S ↦ (G.induce (↑S : Set α)).Connected

theorem tours_eq (G : SimpleGraph α) :
    tours G = (code G).powerset.filter IsSimpleCycle := by
  ext C
  simp [tours,trace_iff]

theorem admissible (G : SimpleGraph α) :
    (G.Connected ∧ (tours G).card = 4) ↔ FourCycles (code G) univ := by
  rw [FourCycles,tours_eq,connected_induce,coe_univ,G.induceUnivIso.connected_iff]
  exact ⟨fun h ↦ ⟨code_on G,h⟩,And.right⟩

theorem unwrap (G : SimpleGraph α) : (connectedSets G).card = N (code G) univ :=
  (number_induced G).symm

/-- Feasibility, attainment, upper bound, and exact winners on Mathlib simple graphs. -/
theorem original (n : ℕ) :
    let V := (univ : Finset (Fin n))
    let good := fun G : SimpleGraph (Fin n) ↦ G.Connected ∧ (tours G).card = 4
    ((∃ G, good G) ↔ 6 ≤ n) ∧
    (∀ G, good G ↔ Pieces (code G) V 4 0 ∨ Pieces (code G) V 1 1) ∧
    (∀ G, good G → (connectedSets G).card ≤ 2 ^ (n - 1) + n + 3) ∧
    ((∃ G, good G ∧ (connectedSets G).card = 2 ^ (n - 1) + n + 3) ↔ 6 ≤ n) ∧
    (∀ G, (good G ∧ (connectedSets G).card = 2 ^ (n - 1) + n + 3) ↔
      ∃! k, Realizes (code G) V k) ∧
    (∀ k, (∃ G, Realizes (code G) V k) ↔ k ∈ labels n) := by
  obtain ⟨a,b,c,d,e,_,_⟩ := complete n
  simp only [admissible,unwrap]
  refine ⟨⟨fun ⟨_,h⟩ ↦ a.mp ⟨_,h⟩,?_⟩,fun _ ↦ full_decomposition,
    fun _ ↦ b _,⟨fun ⟨_,h⟩ ↦ c.mp ⟨_,h⟩,?_⟩,fun _ ↦ d _,fun k ↦ ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨E,g⟩ := a.mpr h
    exact ⟨graphOf E,by rwa [decode g.1]⟩
  · intro h
    obtain ⟨E,g,u⟩ := c.mpr h
    exact ⟨graphOf E,by rw [decode g.1]; exact ⟨g,u⟩⟩
  · rintro ⟨G,h⟩
    exact (e k).mp ⟨_,h⟩
  intro h
  obtain ⟨E,g⟩ := (e k).mpr h
  exact ⟨graphOf E,by rwa [decode g.legal.graph]⟩

end Four
