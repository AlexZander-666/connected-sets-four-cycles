import Base42

/-!
# Comparing rooted pieces

For a root, p counts the other vertices, h counts choices including the root,
s counts the nonempty connected sets avoiding it, and q is the multiplier
contributed by the rest of the graph. We compare integers without division.
-/

namespace Four

/-- Target with p vertices other than a distinguished root and d simple cycles. -/
def target (p d : ℕ) := 2 ^ p + p + d

/-- Reattaching one of the two separated branches is a strict improvement. -/
theorem relocate {a b u v : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (_hu : 1 ≤ u) (hv : 1 ≤ v) :
    a * u + b * v < a * b * u + v ∨ a * u + b * v < u + a * b * v := by
  by_cases h : v < a * u
  · left
    have i := Nat.mul_lt_mul_of_pos_left h (show 0 < b - 1 by omega)
    rw [Nat.sub_mul, Nat.sub_mul, one_mul, one_mul] at i
    have j₁ : v ≤ b * v := Nat.le_mul_of_pos_left v (by omega)
    have j₂ : a * u ≤ b * (a * u) := Nat.le_mul_of_pos_left _ (by omega)
    rw [mul_comm a b, mul_assoc]
    omega
  · right
    have au : u ≤ a * u := Nat.le_mul_of_pos_left _ (by omega)
    have bv : 2 * v ≤ b * v := Nat.mul_le_mul_right _ hb
    have i := Nat.mul_lt_mul_of_pos_left (show u < b * v by omega)
      (show 0 < a - 1 by omega)
    rw [Nat.sub_mul, Nat.sub_mul, one_mul, one_mul] at i
    have j₂ : b * v ≤ a * (b * v) := Nat.le_mul_of_pos_left _ (by omega)
    rw [mul_assoc]
    omega

/-- At least four completions make degree two strictly suboptimal above a triangle. -/
theorem degree_two {p h s q d : ℕ} (hp : 3 ≤ p) (hq : 4 ≤ q) (hd : 1 ≤ d)
    (hh : h + 2 ^ (p - 2) ≤ 2 ^ p + 1) (hs : s < 2 ^ p) :
    q * h + s < q * 2 ^ p + p + d := by
  have factor : 2 ^ p = 4 * 2 ^ (p - 2) := by
    calc
      2 ^ p = 2 ^ (2 + (p - 2)) := by rw [Nat.add_sub_of_le (show 2 ≤ p by omega)]
      _ = _ := by rw [pow_add]; norm_num
  have one : 1 ≤ 2 ^ (p - 2) := Nat.one_le_pow _ _ (by decide)
  have mono := Nat.mul_le_mul_left q (show h ≤ 2 ^ p by omega)
  have delta := Nat.mul_le_mul hq (show 2 ^ (p - 2) - 1 ≤ 2 ^ p - h by omega)
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one] at delta
  omega

/-- At a degree-three root the comparison is sharp. Equality forces a sharp tree
bound and either the minimum external multiplier or the minimum block order. -/
theorem degree_three {p h s q : ℕ} (hp : 3 ≤ p) (hq : 4 ≤ q)
    (hh : h + 2 ^ (p - 3) ≤ 2 ^ p + 1)
    (hs : s ≤ 2 ^ (p - 1) + (p - 1)) :
    q * h + s ≤ q * 2 ^ p + p + 3 ∧
      (q * h + s = q * 2 ^ p + p + 3 →
        s = 2 ^ (p - 1) + (p - 1) ∧ (p = 3 ∨ q = 4)) := by
  have fac : 2 ^ (p - 1) = 4 * 2 ^ (p - 3) := by
    calc
      2 ^ (p - 1) = 2 ^ (2 + (p - 3)) := by congr 1; omega
      _ = _ := by rw [pow_add]; norm_num
  have one : 1 ≤ 2 ^ (p - 3) := Nat.one_le_pow _ _ (by decide)
  have a : 2 ^ (p - 3) - 1 ≤ 2 ^ p - h := by omega
  have mono := Nat.mul_le_mul_left q (show h ≤ 2 ^ p by omega)
  have delta := Nat.mul_le_mul hq a
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one] at delta
  refine ⟨by omega, fun e ↦ ⟨by omega, ?_⟩⟩
  by_cases hmin : p = 3
  · exact Or.inl hmin
  right
  by_contra hbad
  have two : 2 ≤ 2 ^ (p - 3) := Nat.le_self_pow (by omega) 2
  have step := Nat.mul_le_mul (show 5 ≤ q by omega) a
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one] at step
  omega

/-- Shortening a j-cycle (j=k+4) to a (j-1)-cycle and attaching one leaf.
Each side is twice its natural connected-set count. -/
theorem shorten {q : ℕ} (k : ℕ) (hq : 4 ≤ q) :
    q * (2 + (k + 4) * (k + 3)) + (k + 4) * (k + 3) <
    2 * q * (2 + (k + 3) * (k + 2)) + 2 + (k + 3) * (k + 2) := by
  have h := Nat.mul_le_mul_right (2 + k * (k + 3)) hq
  nlinarith [Nat.zero_le (k * k)]

/-- Rooted count in the exceptional block, including the exact tie threshold. -/
theorem exceptional (q : ℕ) :
    (q * 15 + 11 ≤ q * 16 + 7 ↔ 4 ≤ q) ∧
    (q * 15 + 11 = q * 16 + 7 ↔ q = 4) := by omega

theorem diamond_value (t : ℕ) :
    8 * 4 * 2 ^ t + (6 + 3 + t) = target (t + 5) 4 := by
  simp only [target, pow_add]
  ring

theorem cactus_value (t : ℕ) :
    4 ^ 4 * 2 ^ t + (4 * 3 + t) = target (t + 8) 4 := by
  simp only [target, pow_add]
  ring

theorem extra_value : 15 * 4 + (11 + 3) = target 6 4 := by decide

end Four
