module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace OeisA388277

/-! ### Public definitions -/

/-- Number of positive divisors `τ(n)` of `n` (OEIS A000005). -/
def divisorCount (n : ℕ) : ℕ :=
  n.divisors.card

/-- Sum of positive divisors `σ(n)` of `n` (OEIS A000203). -/
def divisorSum (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d

/-- Numerator of the reduced abundancy ratio `σ(n) / n` (OEIS A017665). -/
def abundancyNum (n : ℕ) : ℕ :=
  divisorSum n / Nat.gcd n (divisorSum n)

/-- Denominator of the reduced abundancy ratio `σ(n) / n` (OEIS A017666). -/
def abundancyDen (n : ℕ) : ℕ :=
  n / Nat.gcd n (divisorSum n)

/-- Positive integers `n ≥ 1` whose divisor count dominates their reduced abundancy numerator:
`num(σ(n) / n) ≤ τ(n)`. -/
def IsAbundancyDom (n : ℕ) : Prop :=
  1 ≤ n ∧ abundancyNum n ≤ divisorCount n

/-- Predicate defining membership in OEIS A388277: odd positive integers `k` satisfying
`A000005(2 * k) ≥ A017665(2 * k)`. -/
def IsA388277 (k : ℕ) : Prop :=
  Odd k ∧ abundancyNum (2 * k) ≤ divisorCount (2 * k)

/-- The `12`-prime `35`-digit `{2, 3}`-closed cyclotomic crystal counterexample
`k_0 = 5^3 * 7^6 * 11^2 * 13^3 * 17^2 * 19 * 29^2 * 67 * 109 * 263^2 * 307 * 4733`
in OEIS A388277, satisfying `k_0 ≡ 1 (mod 6)` and `τ(2 k_0) / num(σ(2 k_0) / (2 k_0)) = 7 / 2`. -/
def crystalMinimal : ℕ :=
  5 ^ 3 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 ^ 2 * 19 * 29 ^ 2 * 67 * 109 * 263 ^ 2 * 307 * 4733

/-- An independent `15`-prime `46`-digit `{2, 3}`-closed crystal in OEIS A388277 avoiding
`{29, 109, 263, 4733}`, satisfying `k ≡ 1 (mod 6)` and `IsA388277 k` while failing the undoubled
inequality `abundancyNum k ≤ divisorCount k`. -/
def crystalSeparating : ℕ :=
  5 ^ 2 * 7 ^ 8 * 11 ^ 2 * 13 * 17 ^ 2 * 19 ^ 3 * 31 ^ 2 * 37 ^ 2 * 67 * 181 * 307 *
    331 ^ 2 * 1063 * 2617 * 5233

/-- A `21`-prime `78`-digit `{2, 3}`-closed crystal in OEIS A388277 lying in the complementary
coprime residue class `k ≡ 5 (mod 6)` with `τ(2 k) / num(σ(2 k) / (2 k)) = 245 / 24 > 10`. -/
def crystalHighExcess : ℕ :=
  5 ^ 6 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 ^ 4 * 19 ^ 3 * 29 ^ 2 * 37 ^ 3 * 43 ^ 3 * 67 * 73 *
    109 * 137 ^ 2 * 181 * 257 * 263 ^ 2 * 4733 * 11093 * 19531 * 44371 * 88741

/-- Counting function `|{n ∈ [1, X] : num(σ(n) / n) ≤ τ(n)}|`. -/
def abundancyDomCount (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (fun n => abundancyNum n ≤ divisorCount n)).card

/-- Counting function `|{k ∈ [1, X] : k ∈ A388277}|`. -/
def a388277Count (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter
    (fun k => k % 2 = 1 ∧ abundancyNum (2 * k) ≤ divisorCount (2 * k))).card

theorem abundancyNum_rat_and_a388277_iff :
    (∀ n : ℕ, 1 ≤ n →
      ((divisorSum n : ℚ) / (n : ℚ)).num = (abundancyNum n : ℤ) ∧
        ((divisorSum n : ℚ) / (n : ℚ)).den = abundancyDen n ∧
        Nat.Coprime (abundancyNum n) (abundancyDen n)) ∧
    (∀ k : ℕ, IsA388277 k ↔
      Odd k ∧
        divisorSum (2 * k) ≤ divisorCount (2 * k) * Nat.gcd (2 * k) (divisorSum (2 * k))) ∧
    (∀ k : ℕ, IsA388277 k ↔ Odd k ∧ IsAbundancyDom (2 * k)) := by
  sorry

theorem two_three_closed_crystal_and_extensions :
    (∀ k : ℕ, Odd k → ¬ 3 ∣ k →
      (∀ q : ℕ, q.Prime → 5 ≤ q → (divisorSum k).factorization q ≤ k.factorization q) →
        abundancyNum k =
          2 ^ ((divisorSum k).factorization 2) * 3 ^ ((divisorSum k).factorization 3) ∧
        abundancyNum (2 * k) =
          2 ^ ((divisorSum k).factorization 2 - 1) *
            3 ^ ((divisorSum k).factorization 3 + 1)) ∧
    (∀ k p : ℕ, Odd k → ¬ 3 ∣ k → p.Prime → 5 ≤ p → p ∣ divisorSum k → ¬ p ∣ k →
      divisorCount (2 * (k * p)) = 2 * divisorCount (2 * k) ∧
        p * abundancyNum (2 * (k * p)) ≤ (p + 1) * abundancyNum (2 * k) ∧
        (IsA388277 k → IsA388277 (k * p) ∧
          5 * abundancyNum (2 * (k * p)) ≤ 3 * divisorCount (2 * (k * p)))) ∧
    (∀ k q d m : ℕ, Odd k → ¬ 3 ∣ k → 2 ∣ divisorSum k →
      q.Prime → 5 ≤ q → ¬ q ∣ k → ¬ q ∣ divisorSum k →
      d ∣ abundancyDen k → 2 ∣ m → 2 ≤ m → Nat.Coprime m (abundancyDen k / d) →
      q + 1 = m * d →
        divisorCount (2 * (k * q)) = 2 * divisorCount (2 * k) ∧
          abundancyNum (2 * (k * q)) = m * abundancyNum (2 * k) ∧
          (m * abundancyNum (2 * k) ≤ 2 * divisorCount (2 * k) → IsA388277 (k * q))) := by
  sorry

theorem crystal_counterexamples_complete :
    (crystalMinimal = 13251004376149173877215157354043875 ∧
      IsA388277 crystalMinimal ∧ ¬ 3 ∣ crystalMinimal ∧ crystalMinimal % 6 = 1 ∧
      crystalMinimal.primeFactors.card = 12 ∧
      divisorCount (2 * crystalMinimal) = 580608 ∧
      abundancyNum (2 * crystalMinimal) = 165888 ∧
      abundancyDen (2 * crystalMinimal) = 53389 ∧
      IsAbundancyDom crystalMinimal ∧
      divisorCount crystalMinimal = 290304 ∧
      abundancyNum crystalMinimal = 110592) ∧
    (crystalSeparating = 3510540561515572218132326640273550728159245725 ∧
      IsA388277 crystalSeparating ∧ ¬ 3 ∣ crystalSeparating ∧ crystalSeparating % 6 = 1 ∧
      crystalSeparating.primeFactors.card = 15 ∧
      (∀ p ∈ ({29, 109, 263, 4733} : Finset ℕ), ¬ p ∣ crystalSeparating) ∧
      divisorCount (2 * crystalSeparating) = 6718464 ∧
      abundancyNum (2 * crystalSeparating) = 5971968 ∧
      abundancyDen (2 * crystalSeparating) = 1898285 ∧
      ¬ IsAbundancyDom crystalSeparating ∧
      divisorCount crystalSeparating = 3359232 ∧
      abundancyNum crystalSeparating = 3981312) ∧
    (IsA388277 crystalHighExcess ∧ ¬ 3 ∣ crystalHighExcess ∧ crystalHighExcess % 6 = 5 ∧
      crystalHighExcess.primeFactors.card = 21 ∧
      divisorCount (2 * crystalHighExcess) = 10404495360 ∧
      abundancyNum (2 * crystalHighExcess) = 1019215872 ∧
      abundancyDen (2 * crystalHighExcess) = 301975811 ∧
      24 * divisorCount (2 * crystalHighExcess) = 245 * abundancyNum (2 * crystalHighExcess) ∧
      IsAbundancyDom crystalHighExcess) ∧
    (∀ q ∈ ({41, 173, 811, 1051, 1217} : Finset ℕ),
      IsA388277 (crystalMinimal * q) ∧ ¬ 3 ∣ crystalMinimal * q ∧
        (crystalMinimal * q).primeFactors.card = 13) := by
  sorry

theorem not_all_a388277_dvd_three : ¬ (∀ k : ℕ, IsA388277 k → 3 ∣ k) := by
  sorry

theorem a388277_squarefree_and_prime_pow_iff :
    (∀ k : ℕ, (IsA388277 k ∧ Squarefree k) ↔ k = 3) ∧
    (∀ k : ℕ, (IsA388277 k ∧ k.primeFactors.card ≤ 1) ↔ k = 3) := by
  sorry

theorem divisorSum_prime_pow_factorization_bound (p q e : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    q ^ ((divisorSum (p ^ e)).factorization q) ≤ max (p + 1) (p ^ (q - 1)) * (e + 1) := by
  sorry

theorem a388277_three_dvd_biprime_iff (k : ℕ) :
    (IsA388277 k ∧ 3 ∣ k ∧ k.primeFactors.card = 2) ↔ k = 117 ∨ k = 135 := by
  sorry

theorem a388277_non3_biprime_obstructions (p q a b : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ¬ IsA388277 (p * q ^ b) ∧ ¬ IsA388277 (p ^ a * q) ∧
      ¬ IsA388277 (p ^ 2 * q ^ b) ∧ ¬ IsA388277 (p ^ 2 * q ^ 2) := by
  sorry

theorem abundancyDom_and_a388277_s_unit_finite :
    (∀ S : Finset ℕ, {n : ℕ | IsAbundancyDom n ∧ n.primeFactors ⊆ S}.Finite) ∧
    (∀ S : Finset ℕ, {k : ℕ | IsA388277 k ∧ k.primeFactors ⊆ S}.Finite) ∧
    (∀ T : Set ℕ, T.Infinite → (∀ k ∈ T, IsA388277 k) →
      {p : ℕ | p.Prime ∧ ∃ k ∈ T, p ∣ k}.Infinite) := by
  sorry

theorem odd_abundancyDom_doubling_transfer (k : ℕ) (hk : Odd k) (hdom : IsAbundancyDom k) :
    (¬ IsSquare k →
      IsA388277 k ∧ 4 * abundancyNum (2 * k) ≤ 3 * divisorCount (2 * k)) ∧
    ((divisorSum k).factorization 3 < k.factorization 3 →
      IsA388277 k ∧ 2 * abundancyNum (2 * k) ≤ divisorCount (2 * k)) ∧
    (¬ IsA388277 k ↔
      IsSquare k ∧ k.factorization 3 ≤ (divisorSum k).factorization 3 ∧
        2 * divisorCount k < 3 * abundancyNum k) := by
  sorry

theorem abundancyDom_and_a388277_density_zero :
    (∀ m p : ℕ, 1 ≤ m → p.Prime → ¬ p ∣ m →
      p + 1 ∣ abundancyNum (m * p) * Nat.gcd m (p + 1)) ∧
    (∀ X k : ℕ, (k ≤ X ∧ IsA388277 k) ↔
      k ∈ (Finset.Icc 1 X).filter
        (fun k => k % 2 = 1 ∧ abundancyNum (2 * k) ≤ divisorCount (2 * k))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X →
      (abundancyDomCount X : ℝ) ≤ C * (X : ℝ) / Real.log (Real.log (X : ℝ)) ∧
      (a388277Count X : ℝ) ≤ C * (X : ℝ) / Real.log (Real.log (X : ℝ))) ∧
    Filter.Tendsto (fun X : ℕ => (abundancyDomCount X : ℝ) / (X : ℝ))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun X : ℕ => (a388277Count X : ℝ) / (X : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

end OeisA388277

end
