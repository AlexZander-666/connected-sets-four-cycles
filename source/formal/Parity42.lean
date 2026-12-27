import Graph42

/-!
# Edge circuits and simple cycles

Evenness is tested across every cut. We use the minimal nonempty even edge sets,
prove they coincide with the connected two-regular subgraphs, and count each edge set
once. Thus a chord not selected in the cycle has no effect.
-/
open Finset
open scoped Classical symmDiff
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]

def splits (f : α → Prop) (e : Finset α) : Prop :=
  ∃ x ∈ e, ∃ y ∈ e, f x ∧ ¬ f y

def cut (E : Edges α) (f : α → Prop) := E.filter (splits f)
def balanced (E : Edges α) := ∀ f, (cut E f).card % 2 = 0

structure Circuit (C : Edges α) : Prop where
  ne : C.Nonempty
  even : balanced C
  min : ∀ D ⊆ C, D.Nonempty → balanced D → D = C

def cycles (E : Edges α) := E.powerset.filter Circuit
def D (E : Edges α) := (cycles E).card

variable {E F C R : Edges α} {S T A B : Finset α} {x y z r : α} {f : α → Prop}

omit [DecidableEq α] in
@[simp] theorem mem_cut {e : Finset α} : e ∈ cut E f ↔ e ∈ E ∧ splits f e := mem_filter
@[simp] theorem splits_pair : splits f {x,y} ↔ ¬ (f x ↔ f y) := by
  simp [splits]
  tauto

omit [DecidableEq α] in
@[simp] theorem mem_cycles : C ∈ cycles E ↔ C ⊆ E ∧ Circuit C := by simp [cycles]

omit [DecidableEq α] in
theorem cycles_mono (h : E ⊆ F) : cycles E ⊆ cycles F := by
  intro C hc
  obtain ⟨s,c⟩ := mem_cycles.mp hc
  exact mem_cycles.mpr ⟨s.trans h,c⟩

omit [DecidableEq α] in
theorem find_cycle (h : E.Nonempty) (b : balanced E) : (cycles E).Nonempty := by
  let P := E.powerset.filter fun G ↦ G.Nonempty ∧ balanced G
  have he : E ∈ P := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h,b⟩
  obtain ⟨C,hc,small⟩ := exists_min_image P card ⟨E,he⟩
  obtain ⟨s,a,d⟩ := mem_filter.mp hc
  have sub := mem_powerset.mp s
  refine ⟨C, mem_cycles.mpr ⟨sub,a,d,?_⟩⟩
  intro R sr ar br
  exact eq_of_subset_of_card_le sr (small _ (mem_filter.mpr
    ⟨mem_powerset.mpr (sr.trans sub),ar,br⟩))

theorem parity_xor (E F : Edges α) (f : α → Prop) :
    (cut (E ∆ F) f).card % 2 = ((cut E f).card + (cut F f).card) % 2 := by
  let A := cut E f
  let B := cut F f
  have eq : cut (E ∆ F) f = (A ∪ B) \ (A ∩ B) := by
    ext e
    simp only [A,B,mem_cut,Finset.symmDiff_def,mem_union,mem_sdiff,mem_inter]
    tauto
  have s : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
  rw [eq]
  change _ = (A.card + B.card) % 2
  have := card_sdiff_add_card_eq_card s
  have := card_union_add_card_inter A B
  omega

theorem balanced.xor (h : balanced E) (k : balanced F) : balanced (E ∆ F) := by
  intro f
  rw [parity_xor,Nat.add_mod,h f,k f]

theorem xor_cycle (h : balanced E) (k : balanced F) (n : E ≠ F) :
    (cycles (E ∆ F)).Nonempty := by
  apply find_cycle _ (h.xor k)
  by_contra e
  apply n
  ext t
  have q : t ∉ E ∆ F := fun ht ↦ e ⟨t,ht⟩
  simp only [Finset.symmDiff_def,mem_union,mem_sdiff] at q
  tauto

def Flow (E : Edges α) (x y : α) :=
  ∀ f : α → Prop, (cut E f).card % 2 = if f x ↔ f y then 0 else 1

theorem flow_one (x y : α) : Flow ({{x,y}} : Edges α) x y := by
  intro f
  by_cases a : f x ↔ f y <;> simp [cut, filter_singleton, a]

theorem Flow.add (h : Flow E x y) (k : Flow F y z) : Flow (E ∆ F) x z := by
  intro f
  rw [parity_xor,Nat.add_mod,h f,k f]
  by_cases a : f x <;> by_cases b : f y <;> by_cases c : f z <;> simp [a,b,c]

omit [DecidableEq α] in
theorem Flow.close (h : Flow E x x) : balanced E := by
  intro f
  simpa only [iff_self, if_true] using h f

theorem xor_sub (a : E ⊆ R) (b : F ⊆ R) : E ∆ F ⊆ R := by
  rw [Finset.symmDiff_def]
  exact union_subset (sdiff_subset.trans a) (sdiff_subset.trans b)

/-- Propagating the cut equation along a connected part; no path orientation is counted. -/
theorem Link.flow (l : Link E S x y) : ∃ P ⊆ clip E S, Flow P x y := by
  let f := fun v ↦ ∃ P ⊆ clip E S, Flow P x v
  have h : ∀ u ∈ S, ∀ v ∈ S, adj E u v → f u → f v := by
    rintro u hu v hv e ⟨P,a,b⟩
    exact ⟨P ∆ {{u,v}},xor_sub a (singleton_subset_iff.mpr
      (adj_clip.mpr ⟨e,hu,hv⟩)),b.add (flow_one u v)⟩
  have hf : Flat E S f := fun u hu v hv e ↦ ⟨h u hu v hv e,h v hv u hu e.flip⟩
  apply (l f hf).mp
  exact ⟨∅,empty_subset _,fun g ↦ by simp [cut]⟩

theorem Flat.cut_empty (h : Flat E S f) (a : On E S) : cut E f = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨eE,p⟩ := mem_cut.mp he
  obtain ⟨x,hx,y,hy,_,rfl⟩ := a e eE
  exact splits_pair.mp p (h x hx y hy eE)

omit [DecidableEq α] in
theorem balanced.no_single (b : balanced E) (f : α → Prop) (e : Finset α) :
    cut E f ≠ {e} := by
  intro eq
  have w := b f
  simp [eq] at w

theorem balanced.avoid_edge (b : balanced C) (h : C ⊆ E) (a : On E S)
    {e : Finset α} (ec : e ∈ C) (l : Conn E S) : Conn (E.erase e) S := by
  · refine ⟨l.1, fun x hx y hy f hf ↦ l.2 x hx y hy f ?_⟩
    intro u hu v hv uv
    by_cases n : ({u,v} : Finset α) = e
    · subst e
      by_contra opp
      apply b.no_single f {u,v}
      refine eq_singleton_iff_unique_mem.mpr ⟨mem_cut.mpr ⟨ec,splits_pair.mpr opp⟩,?_⟩
      intro w hw
      obtain ⟨cw,sw⟩ := mem_cut.mp hw
      obtain ⟨i,hi,j,hj,_,rfl⟩ := a w (h cw)
      by_contra ne
      exact splits_pair.mp sw (hf i hi j hj (mem_erase.mpr ⟨ne,h cw⟩))
    exact hf u hu v hv (mem_erase.mpr ⟨n,uv⟩)


end Four
