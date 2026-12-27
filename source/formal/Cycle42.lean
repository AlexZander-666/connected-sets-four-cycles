import Pair42

/-!
# Equivalence with connected two-regular edge sets

All statements refer to an actual simple graph. No condition is imposed on edges of the
ambient graph which are not in the selected edge set. In particular, cycles may have chords.
-/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E F C : Edges α} {S T : Finset α} {r x y : α}

def verts (E : Edges α) : Finset α := E.biUnion id
def IsSimpleCycle (E : Edges α) : Prop :=
  Conn E (verts E) ∧ ∀ x ∈ verts E, (nb E (verts E) x).card = 2

theorem end_mem (e : adj E x y) : x ∈ verts E := mem_biUnion.mpr ⟨_,e,mem_insert_self ..⟩

theorem endpoint (g : On E S) (hx : x ∈ verts E) : ∃ y, adj E x y := by
  obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
  obtain ⟨a,_,b,_,_,rfl⟩ := g e he
  simp only [id_eq,mem_insert,mem_singleton] at xe
  rcases xe with rfl|rfl
  · exact ⟨_,he⟩
  · exact ⟨_,adj.flip he⟩

theorem On.verts_sub (g : On E S) : verts E ⊆ S := by
  intro x hx
  obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
  exact g.sub he xe

theorem On.support (g : On E S) : On E (verts E) := by
  intro e he
  obtain ⟨x,_,y,_,n,rfl⟩ := g e he
  exact ⟨x,end_mem he,y,end_mem (adj.flip he),n,rfl⟩

theorem nb_eq_support (g : On E S) (x : α) : nb E S x = nb E (verts E) x := by
  ext z
  exact mem_nb.trans ((and_congr_left fun e ↦
    ⟨fun _ ↦ end_mem (adj.flip e), fun _ ↦ (edge_info g e).2.1⟩).trans mem_nb.symm)

theorem incident (g : On E S) (x : α) :
    (nb E S x).card = (E.filter fun e ↦ x ∈ e).card := by
  refine card_bij (fun y _ ↦ {x,y}) ?_ ?_ ?_
  · exact fun _ a ↦ mem_filter.mpr ⟨(mem_nb.mp a).2,by simp⟩
  · exact fun _ _ _ _ h ↦ pair_inj.mp h
  · intro e he
    obtain ⟨ee,hx⟩ := mem_filter.mp he
    obtain ⟨a,ha,b,hb,_,rfl⟩ := g _ ee
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ⟨b,mem_nb.mpr ⟨hb,ee⟩,rfl⟩
    · exact ⟨a,mem_nb.mpr ⟨ha,adj.flip ee⟩,pair_comm ..⟩

theorem parity_sum {β : Type*} (s : Finset β) (f g : β → ℕ)
    (h : ∀ i ∈ s, f i % 2 = g i % 2) :
    (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, g i) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha,Nat.add_mod,Nat.add_mod (g a),h _ (mem_insert_self ..)]
    rw [ih (fun i hi ↦ h i (mem_insert_of_mem hi))]

theorem degrees_even (g : On E S) (deg : ∀ x ∈ S, (nb E S x).card % 2 = 0) :
    balanced E := by
  intro f
  let X := S.filter f
  have h₁ : (∑ x ∈ X, (nb E S x).card) % 2 = 0 := by
    have h := parity_sum X (fun x ↦ (nb E S x).card) (fun _ ↦ 0)
      (fun x hx ↦ deg x (mem_filter.mp hx).1)
    simpa using h
  have h₂ : (∑ x ∈ X, (nb E S x).card) =
      ∑ e ∈ E, (X.filter fun x ↦ x ∈ e).card := by
    calc
      _ = ∑ x ∈ X, ∑ e ∈ E, if x ∈ e then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro i _
        rw [incident g, sum_boole, Nat.cast_id]
      _ = _ := by rw [sum_comm]; simp only [sum_boole,Nat.cast_id]
  rw [h₂] at h₁
  have h₃ := parity_sum E (fun e ↦ (X.filter fun x ↦ x ∈ e).card)
    (fun e ↦ if splits f e then 1 else 0) (by
      intro e he
      obtain ⟨x,hx,y,hy,n,rfl⟩ := g e he
      have ss : ({x,y} : Finset α) ⊆ S := by simp [insert_subset_iff,hx,hy]
      have u : X.filter (fun i ↦ i ∈ ({x,y} : Finset α)) =
          ({x,y} : Finset α).filter f := by
        ext i
        simp only [X,mem_filter]
        exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨ss h.1,h.2⟩,h.1⟩⟩
      rw [u]
      by_cases a : f x <;> by_cases b : f y <;>
        simp [filter_insert,filter_singleton,a,b,n])
  rw [sum_boole,Nat.cast_id] at h₃
  exact h₃.symm.trans h₁

/-- A nonempty even subgraph in a connected graph of maximum degree two fills it. -/
theorem fill_two (g : On E S) (c : Conn E S) (deg : ∀ x ∈ S, (nb E S x).card ≤ 2)
    (sub : C ⊆ E) (a : C.Nonempty) (b : balanced C) : C = E := by
  have gc := g.mono sub
  have full : ∀ x ∈ verts C, nb C S x = nb E S x := by
    intro x hx
    obtain ⟨y,xy⟩ := endpoint gc hx
    obtain ⟨z,_,xz,n,_⟩ := b.partner gc xy
    have h := one_lt_card.mpr ⟨y,mem_nb.mpr ⟨(edge_info gc xy).2.1,xy⟩,
      z,mem_nb.mpr ⟨(edge_info gc xz).2.1,xz⟩,n⟩
    exact eq_of_subset_of_card_le (nb_mono sub S x) ((deg x (gc.verts_sub hx)).trans h)
  have push : ∀ x ∈ S, ∀ y ∈ S, adj E x y → x ∈ verts C → adj C x y := by
    intro x _ y hy xy hx
    have h := mem_nb.mpr ⟨hy,xy⟩
    rw [← full x hx] at h
    exact (mem_nb.mp h).2
  have ft : Flat E S (· ∈ verts C) := by
    intro x hx y hy e
    exact ⟨fun h ↦ end_mem (push x hx y hy e h).flip,
           fun h ↦ end_mem (push y hy x hx e.flip h).flip⟩
  obtain ⟨w,hw⟩ := a
  obtain ⟨i,hi,j,_,_,rfl⟩ := gc w hw
  apply Finset.Subset.antisymm sub
  intro e he
  obtain ⟨x,hx,y,hy,_,rfl⟩ := g e he
  exact push _ hx _ hy he ((c.2 _ hi _ hx _ ft).mp (end_mem hw))

theorem Circuit.conn (h : Circuit C) (g : On C S) : Conn C (verts C) := by
  obtain ⟨e,he⟩ := h.ne
  obtain ⟨u,_,v,_,_,rfl⟩ := g e he
  refine conn_of_root (end_mem he) ?_
  intro y hy f hf
  let A := (verts C).filter fun i ↦ f u ↔ f i
  have ia : u ∈ A := mem_filter.mpr ⟨end_mem he,Iff.rfl⟩
  have va : v ∈ A := mem_filter.mpr ⟨end_mem (adj.flip he),
    hf _ (end_mem he) _ (end_mem (adj.flip he)) he⟩
  have c : adj (clip C A) u v := adj_clip.mpr ⟨he,ia,va⟩
  have b : balanced (clip C A) := by
    apply degrees_even (g.restrict A)
    intro x hx
    obtain ⟨xc,fx⟩ := mem_filter.mp hx
    obtain ⟨w,ew⟩ := endpoint g xc
    have row : nb (clip C A) A x = nb C (verts C) x := by
      ext z
      simp only [mem_nb,adj_clip]
      refine ⟨fun h ↦ ⟨(mem_filter.mp h.1).1,h.2.1⟩,?_⟩
      rintro ⟨zc,xz⟩
      have az : z ∈ A := mem_filter.mpr ⟨zc,fx.trans (hf x xc z zc xz)⟩
      exact ⟨az,xz,hx,az⟩
    rw [row,h.degree g.support ew]
  have eq := h.min _ (clip_sub _ _) ⟨_,c⟩ b
  have onA : On C A := eq ▸ g.restrict A
  exact (mem_filter.mp (onA.verts_sub hy)).2

theorem circuit_iff_simple (g : On E S) : Circuit E ↔ IsSimpleCycle E := by
  constructor
  · intro h
    refine ⟨h.conn g, fun x hx ↦ ?_⟩
    obtain ⟨_,e⟩ := endpoint g hx
    exact h.degree g.support e
  rintro ⟨c,d⟩
  obtain ⟨x,hx⟩ := c.1
  obtain ⟨y,e⟩ := endpoint g hx
  exact ⟨⟨_,e⟩,degrees_even g.support (fun u hu ↦ by rw [d u hu]),
    fun _ ↦ fill_two g.support c (fun i hi ↦ (d i hi).le)⟩

theorem simple_count (g : On E S) : D E = (E.powerset.filter IsSimpleCycle).card := by
  unfold D cycles
  exact congrArg card (filter_congr fun _ sub ↦ circuit_iff_simple (g.mono (mem_powerset.mp sub)))

end Four
