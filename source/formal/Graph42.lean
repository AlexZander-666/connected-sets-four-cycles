import Base42

/-!
# Finite undirected graphs and their connected induced sets

A graph on S is a finite set of two-element subsets of S. Connectivity is expressed via
two-colourings: a colouring constant along edges must be constant on the nonempty set.
Isolated vertices are retained in S. No spanning subgraph multiplicity enters the count.
-/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]

abbrev Edges (α : Type*) := Finset (Finset α)

def On (E : Edges α) (S : Finset α) : Prop :=
  ∀ e ∈ E, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ e = {x, y}

def clip (E : Edges α) (S : Finset α) := E.filter (· ⊆ S)
def adj (E : Edges α) (x y : α) := ({x,y} : Finset α) ∈ E
def nb (E : Edges α) (S : Finset α) (x : α) := S.filter (adj E x)

def Flat (E : Edges α) (S : Finset α) (f : α → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, adj E x y → (f x ↔ f y)

def Link (E : Edges α) (S : Finset α) (x y : α) : Prop :=
  ∀ f : α → Prop, Flat E S f → (f x ↔ f y)

def Conn (E : Edges α) (S : Finset α) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, Link E S x y

def comp (E : Edges α) (S : Finset α) (x : α) := S.filter (Link E S x)

def family (E : Edges α) (S : Finset α) := S.powerset.filter (Conn E)
def N (E : Edges α) (S : Finset α) := (family E S).card
def hit (E : Edges α) (S : Finset α) (r : α) := (family E S).filter (r ∈ ·)
def H (E : Edges α) (S : Finset α) (r : α) := (hit E S r).card

/-- No separating vertex, inclusive of one edge. -/
def Block (E : Edges α) (S : Finset α) : Prop :=
  Conn E S ∧ ∀ x ∈ S, Conn E (S.erase x)

def Join (E : Edges α) (A B : Finset α) (r : α) : Prop :=
  A ∩ B = {r} ∧ ∀ x ∈ A, x ≠ r → ∀ y ∈ B, y ≠ r → ¬adj E x y

variable {E F : Edges α} {S T A B : Finset α} {x y z r : α}

theorem On.sub {e : Finset α} (h : On E S) (he : e ∈ E) : e ⊆ S := by
  obtain ⟨u, hu, v, hv, _, rfl⟩ := h e he
  simp [insert_subset_iff, hu, hv]

theorem On.mono (h : On E S) (s : F ⊆ E) : On F S := fun e a ↦ h e (s a)

theorem On.widen (h : On E S) (s : S ⊆ T) : On E T := by
  intro e he
  obtain ⟨u, hu, v, hv, hn, rfl⟩ := h e he
  exact ⟨u, s hu, v, s hv, hn, rfl⟩

theorem On.iff_sub : On E S ↔ E ⊆ S.powersetCard 2 := by
  constructor
  · intro h e he
    refine mem_powersetCard.mpr ⟨h.sub he, ?_⟩
    obtain ⟨x, _, y, _, hn, rfl⟩ := h e he
    exact card_pair hn
  · intro h e he
    obtain ⟨sub, two⟩ := mem_powersetCard.mp (h he)
    obtain ⟨x, y, hn, rfl⟩ := card_eq_two.mp two
    exact ⟨x, sub (by simp), y, sub (by simp), hn, rfl⟩

theorem edge_info (h : On E S) (e : adj E x y) : x ∈ S ∧ y ∈ S ∧ x ≠ y := by
  have b := h.sub e
  have c := (mem_powersetCard.mp (On.iff_sub.mp h e)).2
  exact ⟨b (by simp), b (by simp), fun hx ↦ by subst x; simp at c⟩

theorem adj.flip (h : adj E x y) : adj E y x := by rwa [adj, pair_comm]

@[simp] theorem mem_nb : y ∈ nb E S x ↔ y ∈ S ∧ adj E x y := mem_filter
@[simp] theorem adj_clip : adj (clip E S) x y ↔ adj E x y ∧ x ∈ S ∧ y ∈ S := by
  simp [clip, adj, insert_subset_iff]

theorem On.restrict (h : On E S) (T : Finset α) : On (clip E T) T := by
  intro e a
  obtain ⟨he, sub⟩ := mem_filter.mp a
  obtain ⟨x, _, y, _, hn, rfl⟩ := h e he
  exact ⟨x, sub (by simp), y, sub (by simp), hn, rfl⟩

theorem clip_sub (E : Edges α) (S : Finset α) : clip E S ⊆ E := filter_subset _ _

theorem clip_eq (h : On E S) : clip E S = E := filter_true_of_mem fun _ he ↦ h.sub he

theorem clip_inter (E : Edges α) (A B : Finset α) :
    clip (clip E A) B = clip E (A ∩ B) := by
  ext e
  simp [clip, subset_inter_iff, and_assoc]

theorem clip_small (E : Edges α) (h : T ⊆ S) : clip (clip E S) T = clip E T := by
  rw [clip_inter, inter_eq_right.mpr h]

theorem Flat.mono {f : α → Prop} (h : Flat E S f) (s : T ⊆ S) : Flat E T f :=
  fun _ hx _ hy ↦ h _ (s hx) _ (s hy)

theorem link_refl (E : Edges α) (S : Finset α) (x : α) : Link E S x x :=
  fun _ _ ↦ Iff.rfl

theorem Link.symm (h : Link E S x y) : Link E S y x := fun f hf ↦ (h f hf).symm

theorem Link.trans (h : Link E S x y) (g : Link E S y z) : Link E S x z :=
  fun f hf ↦ (h f hf).trans (g f hf)

theorem Link.mono (h : Link E S x y) (s : S ⊆ T) : Link E T x y :=
  fun f hf ↦ h f (hf.mono s)

theorem adj.link (h : adj E x y) (a : x ∈ S) (b : y ∈ S) : Link E S x y :=
  fun _ hf ↦ hf _ a _ b h

theorem conn_of_root (a : r ∈ S) (h : ∀ y ∈ S, Link E S r y) : Conn E S :=
  ⟨⟨r, a⟩, fun x hx y hy ↦ (h x hx).symm.trans (h y hy)⟩

theorem conn_congr (h : ∀ x ∈ S, ∀ y ∈ S, adj E x y ↔ adj F x y) :
    Conn E S ↔ Conn F S := by
  have fe : ∀ f, Flat E S f ↔ Flat F S f := by
    intro f
    exact ⟨fun g x a y b c ↦ g x a y b ((h x a y b).mpr c),
      fun g x a y b c ↦ g x a y b ((h x a y b).mp c)⟩
  simp only [Conn, Link, fe]

theorem conn_clip (E : Edges α) (s : T ⊆ S) : Conn (clip E S) T ↔ Conn E T :=
  conn_congr fun _ a _ b ↦ by simp [s a, s b]

theorem conn_single (E : Edges α) (r : α) : Conn E {r} := by
  apply conn_of_root (mem_singleton_self r)
  intro y hy
  rw [mem_singleton.mp hy]
  exact link_refl _ _ _ 

theorem conn_pair (h : adj E x y) : Conn E {x,y} := by
  apply conn_of_root (mem_insert_self x {y})
  intro z hz
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact link_refl _ _ _
  · exact h.link (by simp) (by simp)

theorem Conn.union (a : Conn E A) (b : Conn E B) (ar : r ∈ A) (br : r ∈ B) :
    Conn E (A ∪ B) := by
  refine conn_of_root (mem_union_left B ar) ?_
  intro z hz
  rcases mem_union.mp hz with h | h
  · exact (a.2 _ ar _ h).mono subset_union_left
  · exact (b.2 _ br _ h).mono subset_union_right

theorem Conn.attach (h : Conn E S) (hx : x ∈ S) (e : adj E x y) :
    Conn E (insert y S) := by
  have a := h.union (conn_pair e) hx (by simp)
  rwa [union_insert, union_singleton, insert_eq_of_mem (mem_insert_of_mem hx)] at a

@[simp] theorem mem_comp : y ∈ comp E S x ↔ y ∈ S ∧ Link E S x y := mem_filter

theorem mem_comp_self (E : Edges α) (hx : x ∈ S) : x ∈ comp E S x :=
  mem_comp.mpr ⟨hx, link_refl _ _ _⟩

theorem comp_sub (E : Edges α) (S : Finset α) (x : α) : comp E S x ⊆ S :=
  filter_subset _ _

theorem comp_closed (hx : y ∈ comp E S x) (hz : z ∈ S) (e : adj E y z) :
    z ∈ comp E S x := by
  obtain ⟨hy, l⟩ := mem_comp.mp hx
  exact mem_comp.mpr ⟨hz, l.trans (e.link hy hz)⟩

theorem comp_conn (E : Edges α) (hx : x ∈ S) : Conn E (comp E S x) := by
  refine conn_of_root (mem_comp_self E hx) ?_
  intro y hy f hf
  let g := fun v ↦ v ∈ comp E S x ∧ f v
  have hg : Flat E S g := by
    intro u hu v hv e
    exact ⟨fun ⟨a,b⟩ ↦ ⟨comp_closed a hv e, (hf _ a _ (comp_closed a hv e) e).mp b⟩,
      fun ⟨a,b⟩ ↦ ⟨comp_closed a hu e.flip, (hf _ (comp_closed a hu e.flip) _ a e).mpr b⟩⟩
  simpa only [g, mem_comp_self E hx, hy, true_and] using (mem_comp.mp hy).2 g hg

/-- Every two-colour split of a connected set with both colours present has a crossing edge. -/
theorem Conn.cross (h : Conn E S) (f : α → Prop) (hx : x ∈ S) (fx : f x)
    (hy : y ∈ S) (fy : ¬f y) :
    ∃ a ∈ S, ∃ b ∈ S, f a ∧ ¬f b ∧ adj E a b := by
  by_contra! hn
  apply fy
  apply (h.2 _ hx _ hy f ?_).mp fx
  exact fun u hu v hv e ↦ ⟨fun a ↦ by_contra fun b ↦ hn u hu v hv a b e,
    fun b ↦ by_contra fun a ↦ hn v hv u hu b a e.flip⟩

theorem Conn.has_adj (h : Conn E S) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    ∃ z ∈ S, x ≠ z ∧ adj E x z := by
  obtain ⟨a, _, b, hb, e, n, l⟩ := h.cross (x = ·) hx rfl hy ne
  subst a
  exact ⟨b,hb,n,l⟩

@[simp] theorem mem_family : T ∈ family E S ↔ T ⊆ S ∧ Conn E T := by simp [family]
@[simp] theorem mem_hit : T ∈ hit E S r ↔ T ⊆ S ∧ Conn E T ∧ r ∈ T := by
  simp [hit, and_assoc]

theorem count_split (E : Edges α) (S : Finset α) (r : α) :
    N E S = H E S r + N E (S.erase r) := by
  have eq : ((family E S).filter fun t ↦ r ∉ t) = family E (S.erase r) := by
    ext t
    simp only [mem_filter, mem_family, subset_erase]
    tauto
  unfold N H hit
  rw [←eq]
  exact (card_filter_add_card_filter_not (s := family E S) (r ∈ ·)).symm

end Four
