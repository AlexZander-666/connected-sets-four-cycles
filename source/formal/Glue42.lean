import Rename42
import Bound42

/-! # Actual graph union, a finite maximum, and a necessary root comparison -/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E F L R : Edges α} {S A B X Y : Finset α} {x y r : α}

theorem Conn.mono_edges (h : Conn E S) (sub : E ⊆ F) : Conn F S := by
  exact ⟨h.1,fun i hi j hj f hf ↦ h.2 i hi j hj f (fun a u b v e ↦ hf a u b v (sub e))⟩

theorem On.union (l : On L A) (r : On R B) : On (L ∪ R) (A ∪ B) := by
  intro e he
  exact (mem_union.mp he).elim ((l.widen subset_union_left) e) ((r.widen subset_union_right) e)

theorem meet_left (eq : A ∩ B = {r}) : r ∈ A :=
  (mem_inter.mp (show r ∈ A ∩ B by rw [eq];simp)).1

theorem meet_right (eq : A ∩ B = {r}) : r ∈ B :=
  meet_left ((inter_comm ..).trans eq)

theorem in_meet (eq : A ∩ B = {r}) (a : x ∈ A) (b : x ∈ B) : x = r := by
  have n := mem_inter.mpr ⟨a,b⟩
  rw [eq] at n
  exact mem_singleton.mp n

theorem union_join (g : On L A) (h : On R B) (eq : A ∩ B = {r}) : Join (L ∪ R) A B r := by
  refine ⟨eq,?_⟩
  intro x hx nx y hy ny e
  rcases mem_union.mp e with p|p
  · exact ny (in_meet eq (edge_info g p).2.1 hy)
  · exact nx (in_meet eq hx (edge_info h p).1)

theorem union_clip (g : On L A) (h : On R B) (eq : A ∩ B = {r}) :
    clip (L ∪ R) A = L := by
  ext e
  simp only [clip,mem_filter,mem_union]
  refine ⟨fun a ↦ a.1.elim id (fun b ↦ ?_),fun a ↦ ⟨Or.inl a,g.sub a⟩⟩
  obtain ⟨x,hx,y,hy,n,rfl⟩ := h e b
  exact (n ((in_meet eq (a.2 (by simp)) hx).trans
    (in_meet eq (a.2 (by simp)) hy).symm)).elim

theorem union_clip' (g : On L A) (h : On R B) (eq : A ∩ B = {r}) :
    clip (L ∪ R) B = R := by rw [union_comm,union_clip h g ((inter_comm ..).trans eq)]

theorem union_conn (l : Conn L A) (k : Conn R B) (eq : A ∩ B = {r}) :
    Conn (L ∪ R) (A ∪ B) :=
  (l.mono_edges subset_union_left).union (k.mono_edges subset_union_right)
    (meet_left eq) (meet_right eq)

theorem union_D (g : On L A) (h : On R B) (eq : A ∩ B = {r}) : D (L ∪ R) = D L + D R := by
  rw [(union_join g h eq).cycles (g.union h),union_clip g h eq, union_clip' g h eq]

theorem union_N (g : On L A) (h : On R B) (eq : A ∩ B = {r}) :
    N (L ∪ R) (A ∪ B) = H L A r * H R B r + (N L (A.erase r) + N R (B.erase r)) := by
  rw [(union_join g h eq).count, ←H_clip (L ∪ R) (Subset.rfl : A ⊆ A) r,
    ←H_clip (L ∪ R) (Subset.rfl : B ⊆ B) r,
    ←N_clip (L ∪ R) (erase_subset r A),←N_clip (L ∪ R) (erase_subset r B),
    union_clip g h eq,union_clip' g h eq]

theorem union_H (g : On L A) (h : On R B) (eq : A ∩ B = {r}) :
    H (L ∪ R) (A ∪ B) r = H L A r * H R B r := by
  rw [(union_join g h eq).product, ←H_clip (L ∪ R) (Subset.rfl : A ⊆ A) r,
    ←H_clip (L ∪ R) (Subset.rfl : B ⊆ B) r,union_clip g h eq,union_clip' g h eq]

structure Legal (E : Edges α) (S : Finset α) : Prop where
  graph : On E S
  conn : Conn E S
  four : D E = 4

structure Best (E : Edges α) (S : Finset α) : Prop extends Legal E S where
  bound : ∀ F, Legal F S → N F S ≤ N E S

theorem best_exists (h : Legal E S) : ∃ F, Best F S := by
  let Q := (S.powersetCard 2).powerset.filter fun F ↦ Legal F S
  have a : E ∈ Q := mem_filter.mpr ⟨mem_powerset.mpr (On.iff_sub.mp h.graph),h⟩
  obtain ⟨F,f,m⟩ := exists_max_image Q (fun F ↦ N F S) ⟨E,a⟩
  exact ⟨F,(mem_filter.mp f).2,fun G g ↦ m G
    (mem_filter.mpr ⟨mem_powerset.mpr (On.iff_sub.mp g.graph),g⟩)⟩

theorem Join.reroot (j : Join E A B r) (xA : x ∈ A) :
    let σ := Equiv.swap r x
    A ∩ B.image σ = {x} ∧ A ∪ B.image σ = A ∪ B := by
  intro σ
  have a : B.image σ = insert x (B.erase r) := by
    have b : (B.erase r).image σ = B.erase r := by
      refine (image_congr (g:=id) ?_).trans image_id
      intro u hu
      obtain ⟨n,uB⟩ := mem_erase.mp hu
      have ux : u ≠ x := fun eq ↦ n (j.uniq (eq ▸ xA) uB)
      exact Equiv.swap_apply_of_ne_of_ne n ux
    calc
      _ = (insert r (B.erase r)).image σ := by rw [insert_erase j.right]
      _ = _ := by rw [image_insert,b]; simp [σ]
  rw [a]
  constructor
  · ext z
    simp only [mem_inter,mem_insert,mem_erase,mem_singleton]
    exact ⟨fun h ↦ h.2.elim id (fun p ↦ (p.1 (j.uniq h.1 p.2)).elim),
      fun e ↦ ⟨e ▸ xA,Or.inl e⟩⟩
  · ext z
    simp only [mem_union,mem_insert,mem_erase]
    have h : z = x → z ∈ A := fun e ↦ e ▸ xA
    have p : z = r → z ∈ A := fun e ↦ e ▸ j.left
    tauto

theorem Best.root (h : Best E (A ∪ B)) (j : Join E A B r) (xA : x ∈ A)
    (p : 2 ≤ H E B r) : H E A x ≤ H E A r := by
  let σ := Equiv.swap r x
  let L := clip E A
  let R := clip E B
  have g := h.graph
  have l : On L A := g.restrict A
  have a : On R B := g.restrict B
  have c : Conn L A := (conn_clip E Subset.rfl).mpr (j.connected_left h.conn)
  have d : Conn R B := (conn_clip E Subset.rfl).mpr (j.symm.connected_left
    (by rw [union_comm]; exact h.conn))
  have right := a.rename σ
  obtain ⟨q,u⟩ := j.reroot xA
  change A ∩ B.image σ = {x} at q
  change A ∪ B.image σ = A ∪ B at u
  have ok : Legal (L ∪ rename σ R) (A ∪ B.image σ) := by
    refine ⟨l.union right,union_conn c (d.renamed σ) q,?_⟩
    rw [union_D l right q,D_rename]
    exact (j.cycles g).symm.trans h.four
  have v := h.bound _ (u ▸ ok)
  rw [←u,union_N l right q] at v
  rw [u] at v
  have sx : σ r = x := Equiv.swap_apply_left .. 
  have hR : H (rename σ R) (B.image σ) x = H E B r := by
    rw [←sx,H_rename]
    exact H_clip _ Subset.rfl _
  have sR : N (rename σ R) ((B.image σ).erase x) = N E (B.erase r) := by
    rw [←sx,←image_erase',N_rename]
    exact N_clip _ (erase_subset ..)
  rw [hR,sR,show H L A x = H E A x from H_clip _ Subset.rfl _,
    show N L (A.erase x) = N E (A.erase x) from N_clip _ (erase_subset ..),j.count] at v
  have e := count_split E A x
  have e' := count_split E A r
  by_contra! k
  have t := Nat.mul_lt_mul_of_pos_right k (show 0 < H E B r - 1 by omega)
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one] at t
  have ar := Nat.le_mul_of_pos_right (H E A r) (show 0 < H E B r by omega)
  have ax := Nat.le_mul_of_pos_right (H E A x) (show 0 < H E B r by omega)
  omega

end Four
