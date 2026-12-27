import Pack42

/-! # Feasibility obstruction for graphs on at most five vertices -/
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E : Edges α} {S X : Finset α} {r : α}

theorem Bundle.at_least_two (h : Bundle E r X) (a : 0 < D E) : 2 ≤ X.card := by
  by_contra! l
  have e := h.graph.small_acyclic (by rw [card_insert_of_notMem h.fresh];omega)
  simp [D,e] at a

theorem Bundle.mass (h : Bundle E r X) (m : D E ≤ 4) :
    D E ≤ X.card ∧ (D E = 4 → 5 ≤ X.card) := by
  induction X using Finset.strongInductionOn generalizing E with
  | _ X ih =>
    by_cases emp : X = ∅
    · subst X
      have eq : E = ∅ := eq_empty_edges h.graph
      rw [eq,empty_D]
      simp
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
    have pa := card_pos.mpr c.1
    have ax := a.at_least_two
    have ay := b.at_least_two
    have lc : D L ≤ A.card := by
      by_cases two : A.card = 2
      · have u : D L = 1 := (a.pair ca two).cycle_count
        omega
      omega
    have strict : B ⊂ A ∪ B := by
      obtain ⟨i,hi⟩ := c.1
      exact ⟨subset_union_right,fun z ↦ disjoint_left.mp d hi (z (mem_union_left _ hi))⟩
    have rb := ih B strict b rm
    rw [card_union_of_disjoint d]
    omega

theorem Legal.min_order (h : Legal E S) : 6 ≤ S.card := by
  obtain ⟨F,b⟩ := best_exists h
  obtain ⟨r,t⟩ := b.toLegal.some_cut
  have a := ((b.bundle t).mass b.four.le).2 b.four
  rw [card_erase_of_mem t.1] at a
  omega

end Four
