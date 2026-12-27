import Size42

/-! # Exact formulae for a bouquet and the three extremal lists -/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E F L R : Edges α} {S X Y : Finset α} {r : α}
  {ks ls : List Kind}

def wt (ks : List Kind) := (ks.map Kind.size).sum

theorem Pack.weight (h : Pack r E X ks) : X.card = wt ks := by
  induction h with
  | nil => rfl
  | cons a _ d ih =>
    rw [card_union_of_disjoint d,a.size,ih]
    simp [wt]

theorem wt_tally (ks : List Kind) :
    wt ks = ks.count .leaf + 2 * ks.count .triangle + 3 * ks.count .diamond +
      4 * ks.count .bipartite := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [show wt (k::ks) = k.size + wt ks by simp [wt],ih]
    cases k <;> simp [Kind.size] <;> omega

theorem Pack.cycles (h : Pack r E X ks) :
    D E = ks.count .triangle + 3 * ks.count .diamond + 3 * ks.count .bipartite := by
  induction h with
  | nil => exact empty_D
  | @cons L R A B k l a p d ih =>
    rw [union_D a.graph p.graph (common_root_meet _ d),a.cycle_count,ih]
    cases k <;> simp [Kind.cy] <;> omega

theorem Pack.avoid (h : Pack r E X ks) :
    N E X = ks.count .leaf + 3 * ks.count .triangle + 6 * ks.count .diamond +
      11 * ks.count .bipartite := by
  induction h with
  | nil =>
    rw [N_free (by simp)]
    rfl
  | @cons L R A B k l a p d ih =>
    rw [avoid_join a.graph p.graph d a.fresh p.fresh, a.avoid, ih]
    cases k <;> simp [Kind.exc] <;> omega

theorem Pack.through (h : Pack r E X ks) :
    H E (insert r X) r = 2 ^ ks.count .leaf * 4 ^ ks.count .triangle *
      8 ^ ks.count .diamond * 15 ^ ks.count .bipartite := by
  induction h with
  | nil => rw [singleton_H];rfl
  | @cons L R A B k l a p d ih =>
    rw [← common_root_union,union_H a.graph p.graph (common_root_meet _ d),a.through,ih]
    cases k <;> simp [Kind.inc,pow_succ] <;> ring

theorem Pack.total (h : Pack r E X ks) :
    N E (insert r X) =
      2 ^ ks.count .leaf * 4 ^ ks.count .triangle * 8 ^ ks.count .diamond *
        15 ^ ks.count .bipartite +
      (ks.count .leaf + 3 * ks.count .triangle + 6 * ks.count .diamond +
        11 * ks.count .bipartite) := by
  rw [count_split _ _ r,erase_insert h.fresh,h.through,h.avoid]

theorem Pack.permute (h : Pack r E X ks) (p : ks.Perm ls) : Pack r E X ls := by
  induction p generalizing E X with
  | nil => exact h
  | cons k _ ih =>
    cases h with
    | cons a t d => exact Pack.cons a (ih t) d
  | swap k j l =>
    cases h with
    | @cons L R A B _ _ a t d =>
      cases t with
      | @cons U V P Q _ _ b w e =>
        have p := disjoint_union_right.mp d
        have q := Pack.cons b (Pack.cons a w p.2)
          (disjoint_union_right.mpr ⟨p.1.symm,e⟩)
        rwa [union_left_comm L U V, union_left_comm A P Q]
  | trans _ _ ih jh => exact jh (ih h)

/-- The requested explicit representatives, using t leaf edges. -/
def diamonds (t : ℕ) := Kind.diamond :: Kind.triangle :: List.replicate t Kind.leaf
def flowers (t : ℕ) := List.replicate 4 Kind.triangle ++ List.replicate t Kind.leaf
def seven := [Kind.bipartite,Kind.triangle]

theorem wt_diamonds (t : ℕ) : wt (diamonds t) = t + 5 := by
  rw [wt_tally]
  simp [diamonds,List.count_replicate]

theorem wt_flowers (t : ℕ) : wt (flowers t) = t + 8 := by
  rw [wt_tally]
  simp [flowers,List.count_replicate]

theorem wt_seven : wt seven = 6 := by decide

theorem Pack.normal (h : Pack r E X ks) (four : D E = 4)
    (eq : N E (insert r X) = target X.card 4) :
    (∃ t, Pack r E X (diamonds t)) ∨ Pack r E X seven ∨ (∃ t, Pack r E X (flowers t)) := by
  rw [h.cycles] at four
  rw [h.total,h.weight,wt_tally] at eq
  have types :
      (ks.count .triangle = 1 ∧ ks.count .diamond = 1 ∧ ks.count .bipartite = 0) ∨
      (ks.count .triangle = 1 ∧ ks.count .diamond = 0 ∧ ks.count .bipartite = 1) ∨
      (ks.count .triangle = 4 ∧ ks.count .diamond = 0 ∧ ks.count .bipartite = 0) := by omega
  rcases types with ⟨c,d,b⟩ | ⟨c,d,b⟩ | ⟨c,d,b⟩
  · left
    refine ⟨ks.count .leaf,h.permute (List.perm_iff_count.mpr ?_)⟩
    intro k
    cases k <;> simp [diamonds,List.count_replicate,c,d,b]
  · right; left
    have key : ks.count .leaf = 0 := by
      rw [c,d,b] at eq
      unfold target at eq
      norm_num [pow_add] at eq
      by_contra ne
      have u := Nat.one_lt_two_pow ne
      omega
    apply h.permute
    apply List.perm_iff_count.mpr
    intro k
    cases k <;> simp [seven,c,d,b,key]
  · right; right
    refine ⟨ks.count .leaf,h.permute (List.perm_iff_count.mpr ?_)⟩
    intro k
    cases k <;> simp [flowers,List.count_replicate,c,d,b]

end Four
