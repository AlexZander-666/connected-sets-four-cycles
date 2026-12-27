import Bundle42

/-!
# The four possible types of pieces in an equality graph

The data are the edges of the graph, not numerical extremality predicates. The root
is excluded from X. On X the graph is a star with centre w. The root sees all of X
except that it misses w in the bipartite case.
-/
open Finset
open scoped Classical
noncomputable section
namespace Four

inductive Kind
  | leaf
  | triangle
  | diamond
  | bipartite
  deriving DecidableEq, Repr

def Kind.size : Kind → ℕ
  | .leaf => 1
  | .triangle => 2
  | .diamond => 3
  | .bipartite => 4

def Kind.cy : Kind → ℕ
  | .leaf => 0
  | .triangle => 1
  | .diamond | .bipartite => 3

def Kind.inc : Kind → ℕ
  | .leaf => 2
  | .triangle => 4
  | .diamond => 8
  | .bipartite => 15

def Kind.exc : Kind → ℕ
  | .leaf => 1
  | .triangle => 3
  | .diamond => 6
  | .bipartite => 11

variable {α : Type*} [DecidableEq α]

structure Atom (E : Edges α) (r : α) (X : Finset α) (k : Kind) : Prop where
  fresh : r ∉ X
  graph : On E (insert r X)
  size : X.card = k.size
  shape : ∃ w, Star E X w ∧ nb E X r = if k = .bipartite then X.erase w else X

variable {E F : Edges α} {S X Y : Finset α} {r x y w : α} {k : Kind}

theorem Star.conn (h : Star E X w) : Conn E X := conn_hub h.1 h.2.1

theorem Star.no_cycle (h : Star E X w) (g : On E S) : cycles (clip E X) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro C hc
  obtain ⟨s,c⟩ := mem_cycles.mp hc
  have onC := (g.restrict X).mono s
  have aux : ∀ a b, adj C a b → a = w := by
    intro a b e
    obtain ⟨ha,hb,n⟩ := edge_info onC e
    obtain ⟨v,hv,t,l,_⟩ := c.even.partner onC e
    by_contra u
    have bw : b = w := by
      by_contra b'
      exact h.2.2 a ha u b hb b' n (adj_clip.mp (s e)).1
    have vw : v = w := by
      by_contra v'
      exact h.2.2 a ha u v (mem_erase.mp hv).2 v' (edge_info onC t).2.2
        (adj_clip.mp (s t)).1
    exact l (bw.trans vw.symm)
  obtain ⟨e,he⟩ := c.ne
  obtain ⟨a,_,b,_,n,rfl⟩ := onC e he
  exact n ((aux a b he).trans (aux b a (adj.flip he)).symm)

theorem Star.nb (h : Star E X w) (g : On E S) : Four.nb E X w = X.erase w := by
  ext z
  simp only [mem_nb,mem_erase]
  exact ⟨fun t ↦ ⟨(edge_info g t.2).2.2.symm,t.1⟩,fun t ↦ ⟨t.2,h.2.1 _ t.2 t.1⟩⟩

theorem root_extension (h : Conn E X) (y : α) (hy : y ∈ X) (e : adj E r y) :
    Conn E (insert r X) := h.attach hy e.flip

theorem Atom.root_degree (p : Atom E r X k) :
    (nb E X r).card = if k = .bipartite then 3 else k.size := by
  obtain ⟨w,h,eq⟩ := p.shape
  rw [eq]
  split
  · rename_i t
    rw [card_erase_of_mem h.1,p.size,t]
    rfl
  rw [p.size]

theorem Atom.conn (p : Atom E r X k) : Conn E (insert r X) := by
  have a : 0 < (nb E X r).card := by rw [p.root_degree]; cases k <;> decide
  obtain ⟨v,hv⟩ := card_pos.mp a
  obtain ⟨_,s,_⟩ := p.shape
  exact root_extension s.conn v (mem_nb.mp hv).1 (mem_nb.mp hv).2

theorem Atom.cycle_count (p : Atom E r X k) : D E = k.cy := by
  obtain ⟨w,t,_⟩ := p.shape
  have a : (insert r X).erase r = X := erase_insert p.fresh
  have c : Conn E ((insert r X).erase r) := by rw [a]; exact t.conn
  have b : cycles (clip E ((insert r X).erase r)) = ∅ := by
    rw [a]; exact t.no_cycle p.graph
  rw [row_count p.graph (mem_insert_self ..) c b, nb_trim p.graph,p.root_degree]
  cases k <;> decide

theorem Atom.avoid (p : Atom E r X k) : N E X = k.exc := by
  obtain ⟨w,h,_⟩ := p.shape
  rw [h.count,p.size]
  cases k <;> decide

/-- The sole missing rooted choice for a K₂,₃ comes from taking the opposite hub alone. -/
theorem bipartite_choices (nr : r ∉ X) (s : Star E X w) (e : nb E X r = X.erase w) :
    choices E X r = X.powerset.erase {w} := by
  ext t
  rw [mem_choices,mem_erase,mem_powerset]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨?_,a⟩
    intro i
    subst t
    obtain ⟨v,hv,nv,ev⟩ := h.has_adj (mem_insert_self ..) (mem_insert_of_mem
      (mem_singleton_self w)) (fun eq ↦ nr (eq ▸ s.1))
    have vw := mem_singleton.mp ((mem_insert.mp hv).resolve_left nv.symm)
    subst v
    have t := mem_nb.mpr ⟨s.1,ev⟩
    rw [e] at t
    exact notMem_erase w X t
  rintro ⟨n,a⟩
  have all : ∀ v ∈ t, v ≠ w → adj E r v := by
    intro v hv nev
    exact (mem_nb.mp (show v ∈ nb E X r by rw [e];exact mem_erase.mpr ⟨nev,a hv⟩)).2
  refine ⟨a,?_⟩
  by_cases hw : w ∈ t
  · have out : ¬ t ⊆ {w} := fun sub ↦ n (Finset.Subset.antisymm sub
      (singleton_subset_iff.mpr hw))
    obtain ⟨v,hv,ne⟩ := not_subset.mp out
    have m : v ≠ w := fun q ↦ ne (mem_singleton.mpr q)
    exact root_extension (conn_hub hw (fun i hi ↦ s.2.1 i (a hi))) v hv (all v hv m)
  apply conn_hub (mem_insert_self ..)
  intro v hv vne
  have vt := (mem_insert.mp hv).resolve_left vne
  exact all v vt (fun j ↦ hw (j ▸ vt))

theorem Atom.through (p : Atom E r X k) : H E (insert r X) r = k.inc := by
  obtain ⟨w,h,eq⟩ := p.shape
  by_cases b : k = .bipartite
  · subst k
    rw [if_pos rfl] at eq
    rw [H_eq E p.fresh,bipartite_choices p.fresh h eq,
      card_erase_of_mem (mem_powerset.mpr (singleton_subset_iff.mpr h.1)),card_powerset,p.size]
    rfl
  rw [if_neg b] at eq
  have t : ∀ i ∈ X, adj E r i := fun i a ↦ (mem_nb.mp (show i ∈ nb E X r by rwa [eq])).2
  rw [H_full p.fresh t,p.size]
  cases k <;> first | rfl | contradiction

end Four
