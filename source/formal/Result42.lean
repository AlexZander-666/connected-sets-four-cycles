import Classes42

/-! # The full extremal statement and the number of isomorphism classes

The final interface uses the usual adjacency-preserving and adjacency-reflecting
bijection of the vertex types. It applies to `Fin n` and to any finite vertex set.
-/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : Edges α} {F : Edges β} {S : Finset α} {T : Finset β}
  {i j : Model}

/-- Ordinary graph isomorphism, without a marked root or any condition off the vertices. -/
def GraphIso (E : Edges α) (S : Finset α) (F : Edges β) (T : Finset β) :=
  ∃ σ : ↥S ≃ ↥T, ∀ x y : S, adj E x y ↔ adj F (σ x) (σ y)

theorem GraphIso.relabeled (p : GraphIso E S F T) (a : On E S) (b : On F T)
    (n : T.Nonempty) : Isomorphic E S F T := by
  obtain ⟨v,_⟩ := n
  obtain ⟨σ,q⟩ := p
  let f : α → β := fun x ↦ if hx : x ∈ S then (σ ⟨x,hx⟩).val else v
  have h (x : α) (hx : x ∈ S) : f x = (σ ⟨x,hx⟩).val := dif_pos hx
  have u (x : α) (hx : x ∈ S) (y : α) (hy : y ∈ S) :
      adj E x y ↔ adj F (f x) (f y) := by
    rw [h x hx,h y hy]
    exact q ⟨x,hx⟩ ⟨y,hy⟩
  have surj : S.image f = T := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rw [h x hx]
      exact (σ ⟨x,hx⟩).property
    intro hy
    obtain ⟨⟨x,hx⟩,z⟩ := σ.surjective ⟨y,hy⟩
    exact mem_image.mpr ⟨x,hx,by rw [h x hx,z]⟩
  refine ⟨f,surj,card_image_iff.mp (by rw [surj,card_eq_of_equiv σ]),?_⟩
  ext t
  constructor
  · intro hm
    obtain ⟨e,he,rfl⟩ := mem_image.mp hm
    obtain ⟨x,hx,y,hy,_,rfl⟩ := a e he
    rw [image_insert,image_singleton]
    exact (u x hx y hy).mp he
  intro he
  obtain ⟨x,hx,y,hy,_,rfl⟩ := b t he
  rw [←surj] at hx hy
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨{l,r},(u l hl r hr).mpr he,by simp⟩

theorem Realizes.classify (p : Realizes E S i) (q : Realizes F T j) :
    GraphIso E S F T ↔ S.card = T.card ∧ i = j := by
  rw [← p.iso_iff q]
  exact ⟨fun h ↦ h.relabeled p.legal.graph q.legal.graph q.legal.conn.1,
    fun h ↦ h.bijection p.legal.graph⟩

def labels (n : ℕ) : Finset Model :=
  ({.diamond,.exceptional,.cactus} : Finset Model).filter (Model.valid n)

@[simp] theorem mem_labels {n : ℕ} : i ∈ labels n ↔ Model.valid n i := by
  cases i <;> simp [labels]

theorem label_count (n : ℕ) :
    (labels n).card = if n < 6 then 0 else if n = 7 ∨ 9 ≤ n then 2 else 1 := by
  by_cases p : n < 6
  · simp [labels,filter_insert,filter_singleton,Model.valid,p,show ¬6 ≤ n by omega,show n ≠ 7 by omega,
      show ¬9 ≤ n by omega]
  by_cases q : n = 7
  · subst n
    simp [labels,filter_insert,filter_singleton,Model.valid]
  by_cases t : 9 ≤ n
  · simp [labels,filter_insert,filter_singleton,Model.valid,show 6 ≤ n by omega,p,q,t]
  simp [labels,filter_insert,filter_singleton,Model.valid,show 6 ≤ n by omega,p,q,t]

theorem winner_iff :
    (FourCycles E S ∧ N E S = 2 ^ (S.card - 1) + S.card + 3) ↔ ∃! i, Realizes E S i := by
  rw [(exact_maximum S).2.2.1 E]
  refine ⟨fun ⟨j,t⟩ ↦ ⟨j,t,?_⟩,fun q ↦ q.exists⟩
  intro k b
  have h : Isomorphic E S E S := same_model_iso t t rfl
  exact ((b.iso_iff t).mp h).2

theorem attained (S : Finset α) :
    (∃ E, FourCycles E S ∧ N E S = 2 ^ (S.card - 1) + S.card + 3) ↔ 6 ≤ S.card := by
  refine ⟨fun ⟨_,h,_⟩ ↦ (legal_iff.mpr h).min_order,?_⟩
  intro p
  obtain ⟨E,a⟩ := (realize_iff S .diamond).mpr p
  exact ⟨E,((exact_maximum S).2.2.1 E).mpr ⟨_,a⟩⟩

/-- The labels parametrize the isomorphism classes bijectively:
every winner has a unique label, every valid label occurs, and two labeled
graphs are isomorphic exactly when their labels agree. -/
theorem complete (n : ℕ) :
    let V := (univ : Finset (Fin n))
    ((∃ E, FourCycles E V) ↔ 6 ≤ n) ∧
    (∀ E, FourCycles E V → N E V ≤ 2 ^ (n - 1) + n + 3) ∧
    ((∃ E, FourCycles E V ∧ N E V = 2 ^ (n - 1) + n + 3) ↔ 6 ≤ n) ∧
    (∀ E, (FourCycles E V ∧ N E V = 2 ^ (n - 1) + n + 3) ↔ ∃! k, Realizes E V k) ∧
    (∀ k, (∃ E, Realizes E V k) ↔ k ∈ labels n) ∧
    (∀ E F i j, Realizes E V i → Realizes F V j → (GraphIso E V F V ↔ i = j)) ∧
    (labels n).card = (if n < 6 then 0 else if n = 7 ∨ 9 ≤ n then 2 else 1) := by
  let V := (univ : Finset (Fin n))
  have z : V.card = n := card_fin n
  obtain ⟨p,q,_,t⟩ := exact_maximum V
  refine ⟨by rwa [z] at p,by rwa [z] at q,by simpa only [z] using attained V,
    fun E ↦ ?_,fun k ↦ ?_,fun _ _ _ _ a b ↦ ?_,label_count n⟩
  · simpa only [z] using (winner_iff (S := V) (E := E))
  · simpa only [mem_labels,z] using t k
  · simpa using a.classify b

end Four
