import Local42

/-!
# Sharp weighted bound on the whole graph with one possible cut

The auxiliary parameter q is the number of exterior rooted choices. We maintain
q ≥ 4 or all four cycles are still inside the current graph. Single edges have
an exact bound at every q.
-/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]

/-- A union of the listed pieces on disjoint sets of non-root vertices. -/
inductive Pack (r : α) : Edges α → Finset α → List Kind → Prop where
  | nil : Pack r ∅ ∅ []
  | cons {L R : Edges α} {A B : Finset α} {k : Kind} {ks : List Kind}
      (atom : Atom L r A k) (rest : Pack r R B ks) (d : Disjoint A B) :
      Pack r (L ∪ R) (A ∪ B) (k :: ks)

variable {E L R : Edges α} {S X Y A B : Finset α} {r x : α} {q : ℕ}
  {ks : List Kind}

theorem Pack.fresh (h : Pack r E X ks) : r ∉ X := by
  induction h with
  | nil => simp
  | cons a _ _ ih => exact fun i ↦ (mem_union.mp i).elim a.fresh ih

theorem Pack.graph (h : Pack r E X ks) : On E (insert r X) := by
  induction h with
  | nil => intro e he;exact (notMem_empty _ he).elim
  | cons a _ _ ih => rw [← common_root_union];exact a.graph.union ih

theorem Pack.conn (h : Pack r E X ks) : Conn E (insert r X) := by
  induction h with
  | nil => exact conn_single _ _
  | cons a _ d ih => rw [← common_root_union];exact union_conn a.conn ih (common_root_meet _ d)

theorem avoid_join (a : On L (insert r A)) (b : On R (insert r B))
    (d : Disjoint A B) (na : r ∉ A) (nb' : r ∉ B) :
    N (L ∪ R) (A ∪ B) = N L A + N R B := by
  have eq := common_root_meet r d
  have p := (union_join a b eq).sum
  rw [common_root_union,erase_insert (show r ∉ A ∪ B from
    fun i ↦ (mem_union.mp i).elim na nb'),erase_insert na,erase_insert nb'] at p
  rw [p, ← N_clip (L ∪ R) (subset_insert r A), ← N_clip (L ∪ R) (subset_insert r B),
    union_clip a b eq,union_clip' a b eq]

theorem choices_cap (E : Edges α) (nr : r ∉ X) : H E (insert r X) r ≤ 2 ^ X.card := by
  rw [H_eq E nr,← card_powerset]
  exact card_le_card (filter_subset ..)

def Within (E : Edges α) (r : α) (X : Finset α) (q : ℕ) :=
  score E r X q ≤ cap E X q ∧
    (score E r X q = cap E X q → ∃ ks, Pack r E X ks)

theorem combine (a : Bundle L r A) (b : Bundle R r B) (d : Disjoint A B)
    (h₁ : score L r A (q * H R (insert r B) r) ≤ cap L A (q * H R (insert r B) r) ∧
      (score L r A (q * H R (insert r B) r) = cap L A (q * H R (insert r B) r) →
        ∃ k, Atom L r A k))
    (h₂ : Within R r B (q * 2 ^ A.card)) :
    Within (L ∪ R) r (A ∪ B) q := by
  have eq := common_root_meet r d
  have x : score (L ∪ R) r (A ∪ B) q =
      score L r A (q * H R (insert r B) r) + N R B := by
    unfold score
    rw [← common_root_union,union_H a.graph b.graph eq,
      avoid_join a.graph b.graph d a.fresh b.fresh]
    ring
  have y : cap L A (q * H R (insert r B) r) + N R B =
      score R r B (q * 2 ^ A.card) + A.card + D L := by
    unfold score cap
    ring
  have z : cap (L ∪ R) (A ∪ B) q = cap R B (q * 2 ^ A.card) + A.card + D L := by
    unfold cap
    rw [union_D a.graph b.graph eq, card_union_of_disjoint d, pow_add]
    ring
  obtain ⟨u,v⟩ := h₁
  obtain ⟨i,j⟩ := h₂
  refine ⟨by omega,fun e ↦ ?_⟩
  obtain ⟨k,p⟩ := v (by omega)
  obtain ⟨ks,t⟩ := j (by omega)
  exact ⟨k::ks,Pack.cons p t d⟩

omit [DecidableEq α] in
theorem empty_D : D (∅ : Edges α) = 0 := by
  unfold D
  rw [card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro C h
  obtain ⟨s,c⟩ := mem_cycles.mp h
  obtain ⟨e,a⟩ := c.ne
  exact notMem_empty _ (s a)

theorem singleton_H (r : α) : H (∅ : Edges α) (insert r ∅) r = 1 := by
  rw [H_full (notMem_empty r) (fun _ a ↦ (notMem_empty _ a).elim)]
  simp

theorem within_empty (r : α) (q : ℕ) : Within ∅ r ∅ q := by
  refine ⟨?_,fun _ ↦ ⟨[],Pack.nil⟩⟩
  unfold score cap
  rw [singleton_H,N_free (by simp),empty_D]
  simp

theorem bundle_bound (h : Bundle E r X) (m : D E ≤ 4) (pos : 0 < q)
    (cost : 4 ≤ q ∨ D E = 4) : Within E r X q := by
  induction X using Finset.strongInductionOn generalizing E q with
  | _ X ih =>
    by_cases emp : X = ∅
    · subst X
      have eq : E = ∅ := eq_empty_edges h.graph
      rw [eq]
      exact within_empty _ _
    obtain ⟨A,B,cov,d,c,j⟩ := h.peel (nonempty_iff_ne_empty.mpr emp)
    subst X
    let L := clip E (insert r A)
    let R := clip E (insert r B)
    have p : On E (insert r A ∪ insert r B) := by rw [common_root_union];exact h.graph
    have a : Bundle L r A := h.take j
    have b : Bundle R r B := (show Bundle E r (B ∪ A) by rw [union_comm];exact h).take j.symm
    have ca : Conn L A := (conn_clip _ (subset_insert ..)).mpr c
    have de : D E = D L + D R := j.cycles p
    have lm : D L ≤ 4 := by omega
    have rm : D R ≤ 4 := by omega
    have lp := block_dichotomy a.graph (a.block ca) lm
    have ht := H_pos R (mem_insert_self r B)
    have lc : 4 ≤ q * H R (insert r B) r ∨ D L = 0 := by
      rcases cost with w|w
      · exact Or.inl (w.trans (Nat.le_mul_of_pos_right _ ht))
      · exact Or.inl ((b.four_choices (by omega)).trans (Nat.le_mul_of_pos_left _ pos))
    have rc : 4 ≤ q * 2 ^ A.card ∨ D R = 4 := by
      rcases cost with w|w
      · exact Or.inl (w.trans (Nat.le_mul_of_pos_right _ (by positivity)))
      by_cases m₁ : D L = 0
      · exact Or.inr (by omega)
      exact Or.inl (((a.four_choices (by omega)).trans (choices_cap L a.fresh)).trans
        (Nat.le_mul_of_pos_left _ pos))
    have strict : B ⊂ A ∪ B := by
      obtain ⟨i,hi⟩ := c.1
      exact ⟨subset_union_right,fun z ↦ disjoint_left.mp d hi (z (mem_union_left _ hi))⟩
    have hh := ih B strict b rm (show 0 < q * 2 ^ A.card by positivity) rc
    have out := combine a b d (local_bound a ca lm lc) hh
    have eq : L ∪ R = E := j.edge_cover p
    rwa [eq] at out

theorem Best.upper (h : Best E S) :
    N E S ≤ target (S.card - 1) 4 ∧
      (N E S = target (S.card - 1) 4 → ∃ r ∈ S, ∃ ks, Pack r E (S.erase r) ks) := by
  obtain ⟨r,k⟩ := h.toLegal.some_cut
  have t := bundle_bound (h.bundle k) h.four.le (by decide : 0 < 1) (Or.inr h.four)
  unfold Within score cap at t
  rw [one_mul,one_mul,insert_erase k.1,← count_split, card_erase_of_mem k.1,h.four] at t
  exact ⟨t.1, fun e ↦ ⟨r,k.1,t.2 e⟩⟩

theorem Legal.upper (h : Legal E S) : N E S ≤ target (S.card - 1) 4 := by
  obtain ⟨F,k⟩ := best_exists h
  exact (k.bound E h).trans k.upper.1

theorem Legal.pack (h : Legal E S) (n : N E S = target (S.card - 1) 4) :
    ∃ r ∈ S, ∃ ks, Pack r E (S.erase r) ks := by
  have b : Best E S := ⟨h,fun _ g ↦ g.upper.trans_eq n.symm⟩
  exact b.upper.2 n

end Four
