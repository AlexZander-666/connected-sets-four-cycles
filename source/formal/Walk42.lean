import Interface42

/-! # Relating the unordered cycle counter to Mathlib's Walk.IsCycle

The edge set is taken in the full ambient graph. Extra edges on the visited vertices
do not affect the predicate.
-/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α] [Fintype α]
variable {G H : SimpleGraph α} {E : Edges α} {x y : α}

theorem support_neigh (G : SimpleGraph α) (x : α) :
    x ∈ verts (code G) ↔ (G.neighborSet x).Nonempty := by
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := endpoint (code_on G) hx
    exact ⟨y,adj_code.mp hy⟩
  rintro ⟨y,hy⟩
  exact end_mem (adj_code.mpr (show G.Adj x y from hy))

theorem support_degree (G : SimpleGraph α) (x : α) :
    (nb (code G) (verts (code G)) x).card = (G.neighborSet x).ncard := by
  have eq : (↑(nb (code G) (verts (code G)) x) : Set α) = G.neighborSet x := by
    ext y
    simp only [mem_coe,mem_nb,adj_code,SimpleGraph.mem_neighborSet]
    exact ⟨And.right,fun h ↦ ⟨(support_neigh G y).mpr ⟨x,h.symm⟩,h⟩⟩
  rw [←eq,Set.ncard_coe_finset]

theorem cycle_is_simple {p : G.Walk x x} (h : p.IsCycle) :
    IsSimpleCycle (code p.toSubgraph.spanningCoe) := by
  let K := p.toSubgraph.spanningCoe
  have t : (↑(verts (code K)) : Set α) = p.toSubgraph.verts := by
    ext v
    rw [mem_coe,support_neigh]
    refine ⟨fun ⟨_,q⟩ ↦ p.toSubgraph.edge_vert q,?_⟩
    intro hv
    exact Set.nonempty_of_ncard_ne_zero (show (p.toSubgraph.neighborSet v).ncard ≠ 0 by
      rw [h.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp hv)]; decide)
  constructor
  · change Conn (code K) (verts (code K))
    rw [connected_induce,t]
    exact p.toSubgraph_connected.coe
  intro v hv
  rw [support_degree]
  exact h.isCycles_spanningCoe_toSubgraph ((support_neigh K v).mp hv)

theorem cycle_walk (a : IsSimpleCycle (code G)) :
    ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.toSubgraph.spanningCoe = G := by
  have t : G.IsCycles := by
    intro v hv
    rw [←support_degree]
    exact a.2 _ ((support_neigh G v).mpr hv)
  obtain ⟨r,hr⟩ := a.1.1
  let C := G.connectedComponentMk r
  have m : r ∈ C.supp := (C.mem_supp_iff r).mpr rfl
  obtain ⟨p,hp,q⟩ := t.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    m ((support_neigh G r).mp hr)
  refine ⟨r,p,hp,?_⟩
  ext u v
  refine ⟨fun h ↦ p.toSubgraph.adj_sub h,fun h ↦ ?_⟩
  have i : u ∈ verts (code G) := (support_neigh G u).mpr ⟨v,h⟩
  have l : Flat (code G) (verts (code G)) (G.Reachable r) := by
    intro x _ y _ e
    have z := (adj_code.mp e).reachable
    exact ⟨fun b ↦ b.trans z,fun b ↦ b.trans z.symm⟩
  have u' : u ∈ p.toSubgraph.verts := by
    rw [q,C.mem_supp_iff]
    exact SimpleGraph.ConnectedComponent.eq.mpr ((a.1.2 r hr u i _ l).mp .rfl).symm
  exact (hp.adj_toSubgraph_iff_of_isCycles t u' v).mpr h

def Traces (G : SimpleGraph α) (E : Edges α) :=
  ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ 3 ≤ p.length ∧ code p.toSubgraph.spanningCoe = E

theorem trace_iff : Traces G E ↔ E ⊆ code G ∧ IsSimpleCycle E := by
  constructor
  · rintro ⟨x,p,h,_,rfl⟩
    refine ⟨?_,cycle_is_simple h⟩
    intro e he
    obtain ⟨i,j,q,rfl⟩ := mem_code.mp he
    exact mem_code.mpr ⟨_,_,p.toSubgraph.adj_sub q,rfl⟩
  rintro ⟨s,a⟩
  have e := decode ((code_on G).mono s)
  have l : graphOf E ≤ G := fun _ _ h ↦ adj_code.mp (s h.1)
  obtain ⟨v,p,t,z⟩ := cycle_walk (G := graphOf E) (by rwa [e])
  have b : (p.mapLe l).toSubgraph.spanningCoe = graphOf E := by
    calc (p.mapLe l).toSubgraph.spanningCoe = p.toSubgraph.spanningCoe := by
           ext x y
           exact SimpleGraph.Walk.adj_toSubgraph_mapLe l
         _ = _ := z
  have w := SimpleGraph.Walk.IsCycle.mapLe l t
  exact ⟨v,_,w,w.isCircuit.three_le_length,by rw [b,e]⟩

end Four
