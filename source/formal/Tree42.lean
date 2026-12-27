import Partition42
import Bound42

/-! # Sharp bound for the root-deleted tree by cutting one internal edge -/
open Finset
open scoped Classical symmDiff
noncomputable section
namespace Four
variable {α : Type*} [DecidableEq α]
variable {E : Edges α} {S A B : Finset α} {x y r : α}

def Star (E : Edges α) (S : Finset α) (r : α) : Prop :=
  r ∈ S ∧ (∀ x ∈ S, x ≠ r → adj E r x) ∧
    ∀ x ∈ S, x ≠ r → ∀ y ∈ S, y ≠ r → x ≠ y → ¬adj E x y

theorem Star.count (t : Star E S r) : N E S = 2 ^ (S.card - 1) + (S.card - 1) := by
  have h := N_star (E:=E) (notMem_erase r S)
    (fun z a ↦ t.2.1 z (mem_erase.mp a).2 (mem_erase.mp a).1)
    (fun u a v b ↦ t.2.2 u (mem_erase.mp a).2 (mem_erase.mp a).1
      v (mem_erase.mp b).2 (mem_erase.mp b).1)
  rwa [insert_erase t.1, card_erase_of_mem t.1] at h

theorem forest_cut (_g : On E S) (a : cycles E = ∅) (h : adj E x y) :
    ∃ f : α → Prop, f x ∧ ¬ f y ∧ Flat (E.erase {x,y}) S f := by
  by_contra! n
  have link : Link (E.erase {x,y}) S x y := by
    intro f hf
    constructor
    · intro hx
      exact by_contra fun hy ↦ n f hx hy hf
    · intro hy
      exact by_contra fun hx ↦ n (fun i ↦ ¬f i) hx (not_not.mpr hy)
        (fun u hu v hv e ↦ not_congr (hf _ hu _ hv e))
  obtain ⟨P,sub,p⟩ := link.flow
  have z := sub.trans (clip_sub ..)
  have ec := (p.add (flow_one y x)).close
  have pe : ({x,y} : Finset α) ∉ P := fun k ↦ notMem_erase _ _ (z k)
  have s := xor_sub (z.trans (erase_subset ..)) (singleton_subset_iff.mpr h.flip)
  have q : ({x,y} : Finset α) ∈ P ∆ ({{y,x}} : Edges α) := by
    simp [Finset.symmDiff_def,pe,pair_comm y x]
  obtain ⟨C,hc⟩ := find_cycle ⟨_,q⟩ ec
  exact notMem_empty C (a ▸ cycles_mono s hc)

theorem bridge_bound (g : On E S) (h : adj E x y) (f : α → Prop) (_fx : f x) (_fy : ¬f y)
    (k : Flat (E.erase {x,y}) S f) :
    N E S ≤ N E (S.filter f) + N E (S.filter (fun z ↦ ¬f z)) + 2 ^ (S.card - 2) := by
  let A := S.filter f
  let B := S.filter fun z ↦ ¬f z
  let U := (S.erase x).erase y
  let I := U.powerset.image fun t ↦ insert x (insert y t)
  obtain ⟨hx,hy,n⟩ := edge_info g h
  have cU : U.card = S.card - 2 := by
    unfold U
    rw [card_erase_of_mem (mem_erase.mpr ⟨n.symm,hy⟩),card_erase_of_mem hx]
    omega
  have cover : family E S ⊆ family E A ∪ family E B ∪ I := by
    intro t ht
    obtain ⟨s,c⟩ := mem_family.mp ht
    by_cases a : t ⊆ A
    · exact mem_union_left _ (mem_union_left _ (mem_family.mpr ⟨a,c⟩))
    by_cases b : t ⊆ B
    · exact mem_union_left _ (mem_union_right _ (mem_family.mpr ⟨b,c⟩))
    obtain ⟨u,hu,nu⟩ := not_subset.mp a
    obtain ⟨v,hv,nv⟩ := not_subset.mp b
    have q : ¬f u := fun p ↦ nu (mem_filter.mpr ⟨s hu,p⟩)
    have w : f v := by_contra fun p ↦ nv (mem_filter.mpr ⟨s hv,p⟩)
    obtain ⟨i,hi,j,hj,fi,fj,e⟩ := c.cross f hv w hu q
    have ij : ({i,j} : Finset α) = {x,y} := by
      by_contra ne
      exact fj ((k i (s hi) j (s hj) (mem_erase.mpr ⟨ne,e⟩)).mp fi)
    have p : ({x,y} : Finset α) ⊆ t := by rw [← ij]; simp [insert_subset_iff,hi,hj]
    have xt : x ∈ t := p (by simp)
    have yt : y ∈ t := p (by simp)
    refine mem_union_right _ (mem_image.mpr ⟨(t.erase x).erase y,
      mem_powerset.mpr (erase_subset_erase _ (erase_subset_erase _ s)),?_⟩)
    rw [insert_erase (mem_erase.mpr ⟨n.symm,yt⟩), insert_erase xt]
  have ub : I.card ≤ 2 ^ (S.card - 2) :=
    card_image_le.trans_eq ((card_powerset U).trans (congrArg (2 ^ ·) cU))
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) ub))

theorem pow_split {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    2 ^ a + 2 ^ b ≤ 2 ^ (a + b - 2) + 4 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [show 2+i+(2+j)-2 = 2+(i+j) by omega,pow_add,pow_add,pow_add,pow_add]
  have l : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by decide)
  have k : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
  nlinarith

theorem internal_strict (g : On E S) (a : cycles E = ∅) (h : adj E x y)
    (u : 2 ≤ (nb E S x).card) (v : 2 ≤ (nb E S y).card) :
    N E S < 2 ^ (S.card - 1) + (S.card - 1) := by
  obtain ⟨f,fx,fy,k⟩ := forest_cut g a h
  obtain ⟨hx,hy,n⟩ := edge_info g h
  have aux : ∀ i j, i ∈ S → i ≠ j → 2 ≤ (nb E S i).card →
      ({i,j} : Finset α) = {x,y} →
      ∃ z ∈ S, i ≠ z ∧ (f i ↔ f z) := by
    intro i j hi _ d q
    obtain ⟨z,hz,ne⟩ := exists_mem_ne d j
    obtain ⟨zz,e⟩ := mem_nb.mp hz
    have np : ({i,z} : Finset α) ≠ {x,y} := by rw [←q]; exact mt pair_inj.mp ne
    exact ⟨z,zz,(edge_info g e).2.2,k i hi z zz (mem_erase.mpr ⟨np,e⟩)⟩
  obtain ⟨z,hz,nz,fz⟩ := aux x y hx n u rfl
  obtain ⟨w,hw,nw,fw⟩ := aux y x hy n.symm v (pair_comm ..)
  have da : 2 ≤ (S.filter f).card := one_lt_card.mpr ⟨x,mem_filter.mpr ⟨hx,fx⟩,
    z,mem_filter.mpr ⟨hz,fz.mp fx⟩,nz⟩
  have db : 2 ≤ (S.filter fun i ↦ ¬ f i).card := one_lt_card.mpr
    ⟨y,mem_filter.mpr ⟨hy,fy⟩,w,mem_filter.mpr ⟨hw,fun t ↦ fy (fw.mpr t)⟩,nw⟩
  have prod := pow_split da db
  have tot := card_filter_add_card_filter_not (s:=S) f
  rw [tot] at prod
  have factor : 2 ^ (S.card - 1) = 2 * 2 ^ (S.card - 2) := by
    rw [show S.card-1 = (S.card-2)+1 by omega,pow_succ,mul_comm]
  have m := bridge_bound g h f fx fy k
  have p := N_lt E (S.filter f)
  have q := N_lt E (S.filter fun i ↦ ¬ f i)
  omega

theorem exists_internal (g : On E S) (c : Conn E S) (p : 3 ≤ S.card) :
    ∃ x ∈ S, 2 ≤ (nb E S x).card := by
  obtain ⟨x,hx,y,hy,_,_,n,_,_⟩ := two_lt_card.mp p
  obtain ⟨z,hz,xz,e⟩ := c.has_adj hx hy n
  have out : ¬ S ⊆ ({x,z} : Finset α) := by
    intro h
    have q := card_le_card h
    rw [card_pair xz] at q
    omega
  obtain ⟨u,hu,nu⟩ := not_subset.mp out
  obtain ⟨a,ha,b,hb,pa,pb,ab⟩ := c.cross (· ∈ ({x,z} : Finset α)) hx (by simp) hu nu
  have q : ∃ t ∈ ({x,z} : Finset α), adj E a t := by
    simp only [mem_insert,mem_singleton] at pa
    rcases pa with rfl|rfl
    · exact ⟨_,by simp,e⟩
    · exact ⟨_,by simp,e.flip⟩
  obtain ⟨t,ht,at'⟩ := q
  exact ⟨a,ha,one_lt_card.mpr ⟨b,mem_nb.mpr ⟨hb,ab⟩,t,
    mem_nb.mpr ⟨(edge_info g at').2.1,at'⟩,fun a ↦ pb (a ▸ ht)⟩⟩

theorem tree_bound (g : On E S) (c : Conn E S) (p : 3 ≤ S.card) (a : cycles E = ∅) :
    N E S ≤ 2 ^ (S.card - 1) + (S.card - 1) ∧
    (N E S = 2 ^ (S.card - 1) + (S.card - 1) → ∃ r, Star E S r) := by
  obtain ⟨r,hr,d⟩ := exists_internal g c p
  by_cases k : ∃ x, adj E r x ∧ 2 ≤ (nb E S x).card
  · obtain ⟨x,e,v⟩ := k
    have j := internal_strict g a e d v
    exact ⟨j.le,fun eq ↦ (j.ne eq).elim⟩
  have low : ∀ x, adj E r x → ∀ y ∈ S, adj E x y → y = r := by
    intro x ex y hy ey
    by_contra ne
    exact k ⟨x,ex,one_lt_card.mpr ⟨y,mem_nb.mpr ⟨hy,ey⟩,
      r,mem_nb.mpr ⟨hr,ex.flip⟩,ne⟩⟩
  have hub : ∀ x ∈ S, x ≠ r → adj E r x := by
    intro x hx ne
    by_contra q
    obtain ⟨u,_,v,hv,b,z,e⟩ := c.cross (fun i ↦ i = r ∨ adj E r i) hr (Or.inl rfl)
      hx (not_or.mpr ⟨ne,q⟩)
    rcases b with h|h
    · subst u; exact z (Or.inr e)
    exact z (Or.inl (low u h v hv e))
  have t : Star E S r := ⟨hr,hub,fun x hx nx y hy ny _ e ↦ ny (low x (hub x hx nx) y hy e)⟩
  exact ⟨t.count.le,fun _ ↦ ⟨r,t⟩⟩

end Four
