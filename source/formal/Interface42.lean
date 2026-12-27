import Main42
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! # Interface with Mathlib simple graphs and connectivity by walks -/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α] [Fintype α]
variable {G H : SimpleGraph α} {E F : Edges α} {S : Finset α} {x y : α}

def graphOf (E : Edges α) : SimpleGraph α where
  Adj x y := adj E x y ∧ x ≠ y
  symm := ⟨fun _ _ h ↦ ⟨h.1.flip,h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

def code (G : SimpleGraph α) : Edges α :=
  univ.powerset.filter fun e ↦ ∃ x y, G.Adj x y ∧ e = {x,y}

@[simp] theorem mem_code {e : Finset α} : e ∈ code G ↔ ∃ x y, G.Adj x y ∧ e = {x,y} := by
  simp [code]

theorem code_on (G : SimpleGraph α) : On (code G) univ := by
  intro e he
  obtain ⟨x,y,a,h⟩ := mem_code.mp he
  exact ⟨x,mem_univ _,y,mem_univ _,a.ne,h⟩

@[simp] theorem adj_code : adj (code G) x y ↔ G.Adj x y := by
  refine ⟨fun h ↦ ?_,fun h ↦ mem_code.mpr ⟨x,y,h,rfl⟩⟩
  have n := (edge_info (code_on G) h).2.2
  obtain ⟨u,v,a,e⟩ := mem_code.mp h
  have b : x ∈ ({u,v} : Finset α) := by rw [←e];simp
  have c : y ∈ ({u,v} : Finset α) := by rw [←e];simp
  simp only [mem_insert,mem_singleton] at b c
  rcases b with rfl|rfl <;> rcases c with rfl|rfl
  · exact (n rfl).elim
  · exact a
  · exact a.symm
  exact (n rfl).elim

theorem decode (g : On E S) : code (graphOf E) = E := by
  ext e
  constructor
  · intro u
    obtain ⟨x,y,a,rfl⟩ := mem_code.mp u
    exact a.1
  intro v
  obtain ⟨x,_,y,_,n,rfl⟩ := g e v
  exact mem_code.mpr ⟨x,y,⟨v,n⟩,rfl⟩

@[simp] theorem encode (G : SimpleGraph α) : graphOf (code G) = G := by
  ext x y
  change (adj (code G) x y ∧ x ≠ y) ↔ G.Adj x y
  rw [adj_code]
  exact ⟨And.left,fun e ↦ ⟨e,e.ne⟩⟩

theorem connected_induce (G : SimpleGraph α) (S : Finset α) :
    Conn (code G) S ↔ (G.induce (↑S : Set α)).Connected := by
  let K := G.induce (↑S : Set α)
  constructor
  · rintro ⟨⟨r,hr⟩,c⟩
    rw [SimpleGraph.connected_iff]
    refine ⟨?_,⟨⟨r,hr⟩⟩⟩
    intro u v
    let f : α → Prop := fun x ↦ ∃ h : x ∈ S, K.Reachable u ⟨x,h⟩
    have a : Flat (code G) S f := by
      intro x hx y hy h
      have e : K.Adj ⟨x,hx⟩ ⟨y,hy⟩ := (adj_code (G := G) (x := x) (y := y)).mp h
      exact ⟨fun ⟨_,p⟩ ↦ ⟨hy,p.trans e.reachable⟩,fun ⟨_,p⟩ ↦ ⟨hx,p.trans e.symm.reachable⟩⟩
    obtain ⟨_,q⟩ := (c _ u.property _ v.property f a).mp ⟨u.property,.rfl⟩
    exact q
  intro c
  obtain ⟨u⟩ := c.nonempty
  refine ⟨⟨_,u.property⟩,?_⟩
  intro x hx y hy f p
  have aux (i j : S) (w : K.Reachable i j) : f i ↔ f j := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at w
    induction w with
    | refl => exact Iff.rfl
    | @tail i j _ e ih => exact ih.trans (p i i.property j j.property (adj_code.mpr e))
  exact aux ⟨x,hx⟩ ⟨y,hy⟩ (c.preconnected ..)

theorem number_induced (G : SimpleGraph α) :
    N (code G) univ =
      (univ.powerset.filter fun S : Finset α ↦ (G.induce (↑S : Set α)).Connected).card := by
  simp only [N,family,connected_induce]

end Four
