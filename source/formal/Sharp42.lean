import Build42

/-! # Exact maximum and the complete list of attaining constructions -/
open Finset
open scoped Classical
noncomputable section
namespace Four

/-- The common-root diamond plus triangle, the exceptional K₂,₃ plus triangle,
and the four common-root triangles, respectively. -/
inductive Model
  | diamond
  | exceptional
  | cactus
  deriving DecidableEq, Repr

def Model.valid (n : ℕ) : Model → Prop
  | .diamond => 6 ≤ n
  | .exceptional => n = 7
  | .cactus => 9 ≤ n

def Model.parts (n : ℕ) : Model → List Kind
  | .diamond => diamonds (n - 6)
  | .exceptional => seven
  | .cactus => flowers (n - 9)

variable {α : Type*} [DecidableEq α]
variable {E F : Edges α} {S X : Finset α} {r : α} {k : Model}

def Realizes (E : Edges α) (S : Finset α) (k : Model) :=
  ∃ r ∈ S, Pack r E (S.erase r) (Model.parts S.card k)

theorem weight_iff {n : ℕ} (p : 1 ≤ n) (k : Model) :
    wt (Model.parts n k) = n - 1 ↔ Model.valid n k := by
  cases k <;> simp only [Model.parts,Model.valid,wt_diamonds,wt_seven,wt_flowers] <;> omega

theorem Realizes.valid (h : Realizes E S k) : Model.valid S.card k := by
  obtain ⟨r,hr,a⟩ := h
  apply (weight_iff (card_pos.mpr ⟨r,hr⟩) k).mp
  rw [←a.weight, card_erase_of_mem hr]

theorem realize_iff (S : Finset α) (k : Model) :
    (∃ E, Realizes E S k) ↔ Model.valid S.card k := by
  refine ⟨fun ⟨_,h⟩ ↦ h.valid,fun v ↦ ?_⟩
  have p : 1 ≤ S.card := by cases k <;> simp only [Model.valid] at v <;> omega
  obtain ⟨r,hr⟩ := card_pos.mp p
  obtain ⟨E,a⟩ := build_pack (Model.parts S.card k) (notMem_erase r S)
    (by rw [card_erase_of_mem hr,(weight_iff p k).mpr v])
  exact ⟨E,r,hr,a⟩

theorem Realizes.legal (h : Realizes E S k) : Legal E S := by
  obtain ⟨r,hr,a⟩ := h
  have g := a.graph
  have c := a.conn
  rw [insert_erase hr] at g c
  refine ⟨g,c,?_⟩
  rw [a.cycles]
  cases k <;> simp [Model.parts,diamonds,flowers,seven,List.count_replicate]

theorem Realizes.value (h : Realizes E S k) : N E S = target (S.card - 1) 4 := by
  have v := h.valid
  obtain ⟨r,hr,a⟩ := h
  have t := a.total
  rw [insert_erase hr] at t
  rw [t]
  cases k with
  | diamond =>
    simp only [Model.valid] at v
    rw [show S.card-1 = S.card-6+5 by omega]
    simp [Model.parts,diamonds,List.count_replicate,target,pow_add]
    ring
  | exceptional =>
    simp only [Model.valid] at v
    rw [v]
    decide
  | cactus =>
    simp only [Model.valid] at v
    rw [show S.card-1 = S.card-9+8 by omega]
    simp [Model.parts,flowers,List.count_replicate,target,pow_add]
    ring

theorem Legal.equality (h : Legal E S) :
    N E S = target (S.card - 1) 4 ↔ ∃ k, Realizes E S k := by
  refine ⟨fun e ↦ ?_,fun ⟨_,a⟩ ↦ a.value⟩
  obtain ⟨r,hr,ks,b⟩ := h.pack e
  have p := b.normal h.four (by rw [insert_erase hr,card_erase_of_mem hr];exact e)
  rcases p with ⟨t,a⟩|a|⟨t,a⟩
  · have s := a.weight
    rw [card_erase_of_mem hr,wt_diamonds] at s
    refine ⟨.diamond,r,hr,?_⟩
    rw [Model.parts,show S.card - 6 = t by omega]
    exact a
  · exact ⟨.exceptional,r,hr,a⟩
  · have s := a.weight
    rw [card_erase_of_mem hr,wt_flowers] at s
    refine ⟨.cactus,r,hr,?_⟩
    rw [Model.parts,show S.card - 9 = t by omega]
    exact a

theorem feasible (S : Finset α) : (∃ E, Legal E S) ↔ 6 ≤ S.card := by
  refine ⟨fun ⟨_,g⟩ ↦ g.min_order,fun h ↦ ?_⟩
  obtain ⟨E,k⟩ := (realize_iff S .diamond).mpr h
  exact ⟨E,k.legal⟩

/-- Exact four-cycle problem using the original connected two-regular edge-set definition. -/
def FourCycles (E : Edges α) (S : Finset α) : Prop :=
  On E S ∧ Conn E S ∧ (E.powerset.filter IsSimpleCycle).card = 4

theorem legal_iff : Legal E S ↔ FourCycles E S := by
  refine ⟨fun h ↦ ⟨h.graph,h.conn,(simple_count h.graph).symm.trans h.four⟩,?_⟩
  rintro ⟨g,c,d⟩
  exact ⟨g,c,(simple_count g).trans d⟩

theorem exact_maximum (S : Finset α) :
    ((∃ E, FourCycles E S) ↔ 6 ≤ S.card) ∧
    (∀ E, FourCycles E S → N E S ≤ 2 ^ (S.card - 1) + S.card + 3) ∧
    (∀ E, (FourCycles E S ∧ N E S = 2 ^ (S.card - 1) + S.card + 3) ↔
      ∃ k, Realizes E S k) ∧
    (∀ k, (∃ E, Realizes E S k) ↔ Model.valid S.card k) := by
  refine ⟨by simp only [← legal_iff]; exact feasible S,?_,?_,realize_iff S⟩
  · intro E h
    have t := legal_iff.mpr h
    have a := t.upper
    have b := t.min_order
    unfold target at a
    omega
  · intro E
    constructor
    · rintro ⟨h,c⟩
      have l := legal_iff.mpr h
      have b := l.min_order
      apply l.equality.mp
      unfold target
      omega
    · rintro ⟨k,t⟩
      have a := t.value
      have b := t.legal.min_order
      unfold target at a
      exact ⟨legal_iff.mp t.legal,by omega⟩

end Four
