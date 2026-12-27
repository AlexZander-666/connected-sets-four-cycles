import Original42

/-! # An unoriented simple cycle is exactly a rotation or a reversed rotation

Path uniqueness in the proof below concerns the same edge set, not arbitrary paths
between the same vertices. In particular the graph may have chords.
-/
open SimpleGraph
open scoped Sym2 Classical
noncomputable section
namespace Four
variable {α : Type*} {G : SimpleGraph α} {x y : α}

theorem path_agree {p q : G.Walk x y} (a : p.IsPath) (b : q.IsPath)
    (h : ∀ e ∈ p.edges, e ∈ q.edges) : p = q := by
  induction p with
  | nil => exact (Walk.isPath_iff_nil.mp b).eq_nil.symm
  | @cons u v w e p ih =>
    have i : s(u,v) ∈ q.edges := h _ (by simp)
    have z := b.eq_snd_of_mem_edges i
    cases q with
    | nil => simp at i
    | @cons t _ _ f q =>
      rw [Walk.snd_cons] at z
      subst v
      obtain ⟨c,m⟩ := (Walk.cons_isPath_iff _ _).mp a
      have d := ((Walk.cons_isPath_iff _ _).mp b).1
      suffices p = q by rw [this]
      apply ih c d
      intro r j
      have k := h r (by simp [j])
      rw [Walk.edges_cons,List.mem_cons] at k
      exact k.resolve_left (fun eq ↦ m (p.fst_mem_support_of_mem_edges (eq ▸ j)))

theorem same_start {p q : G.Walk x x} (a : p.IsCycle) (b : q.IsCycle)
    (i : p.snd = q.snd) (h : ∀ e ∈ p.edges, e ∈ q.edges) : p = q := by
  cases p with
  | nil => exact (a.not_nil .nil).elim
  | @cons u v _ e p =>
    cases q with
    | nil => exact (b.not_nil .nil).elim
    | @cons t s _ f q =>
      rw [Walk.snd_cons,Walk.snd_cons] at i
      subst v
      obtain ⟨c,m⟩ := (Walk.cons_isCycle_iff _ _).mp a
      have d := ((Walk.cons_isCycle_iff _ _).mp b).1
      suffices p = q by rw [this]
      apply path_agree c d
      intro r j
      have k := h r (by simp [j])
      rw [Walk.edges_cons,List.mem_cons] at k
      exact k.resolve_left (fun eq ↦ m (eq ▸ j))

theorem same_or_reverse {p q : G.Walk x x} (a : p.IsCycle) (b : q.IsCycle)
    (h : ∀ e ∈ p.edges, e ∈ q.edges) : p = q ∨ p = q.reverse := by
  by_cases i : p.snd = q.snd
  · exact Or.inl (same_start a b i h)
  right
  have c : q.toSubgraph.spanningCoe.Adj x q.snd :=
    Walk.adj_toSubgraph_iff_mem_edges.mpr (Walk.mk_start_snd_mem_edges b.not_nil)
  have u := b.isCycles_spanningCoe_toSubgraph.existsUnique_ne_adj c
  have v : q.toSubgraph.spanningCoe.Adj x p.snd :=
    Walk.adj_toSubgraph_iff_mem_edges.mpr (h _ (Walk.mk_start_snd_mem_edges a.not_nil))
  have w : q.toSubgraph.spanningCoe.Adj x q.penultimate :=
    Walk.adj_toSubgraph_iff_mem_edges.mpr (by rw [Sym2.eq_swap];exact Walk.mk_penultimate_end_mem_edges b.not_nil)
  apply same_start a b.reverse
  · rw [Walk.snd_reverse]
    exact u.unique ⟨Ne.symm i,v⟩ ⟨b.snd_ne_penultimate,w⟩
  intro e he
  simpa using h _ he

variable [DecidableEq α] [Fintype α]

theorem same_trace_iff {p : G.Walk x x} {q : G.Walk y y} (a : p.IsCycle) (b : q.IsCycle) :
    code p.toSubgraph.spanningCoe = code q.toSubgraph.spanningCoe ↔
    ∃ h : x ∈ q.support, p = q.rotate x h ∨ p = (q.rotate x h).reverse := by
  constructor
  · intro eq
    have step (e : Sym2 α) (he : e ∈ p.edges) : e ∈ q.edges := by
      have t := congrArg graphOf eq
      rw [encode,encode] at t
      induction e using Sym2.inductionOn with
      | _ i j =>
        have u : p.toSubgraph.spanningCoe.Adj i j := Walk.adj_toSubgraph_iff_mem_edges.mpr he
        rw [t] at u
        exact Walk.adj_toSubgraph_iff_mem_edges.mp u
    have z := q.fst_mem_support_of_mem_edges (step _ (Walk.mk_start_snd_mem_edges a.not_nil))
    exact ⟨z,same_or_reverse a (b.rotate z) (fun e he ↦
      (q.rotate_edges x z).perm.mem_iff.mpr (step e he))⟩
  rintro ⟨h,t⟩
  apply congrArg code
  ext i j
  simp only [Subgraph.spanningCoe_adj,Walk.adj_toSubgraph_iff_mem_edges]
  rcases t with rfl|rfl
  · exact (q.rotate_edges _ h).perm.mem_iff
  rw [Walk.edges_reverse,List.mem_reverse]
  exact (q.rotate_edges _ h).perm.mem_iff

end Four
