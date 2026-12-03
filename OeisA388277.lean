module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Prime

/-!
# Counterexamples, Diophantine Classification, and Quantitative Density Zero for OEIS A388277

OEIS sequence A388277 (Antti Karttunen, September 21, 2025) consists of all odd positive integers
`k` such that `tau(2k) >= num(sigma(2k) / (2k))`, equivalently `sigma(2k) <= tau(2k) * gcd(2k,
sigma(2k))`, where `tau = A000005` is the divisor-counting function, `sigma = A000203` is the
sum-of-divisors function, and `num(sigma(n) / n) = A017665(n)` is the numerator of the reduced
abundancy ratio. Every one of the first `177` terms of A388277 below `10^12` is divisible by `3`,
and on November 30, 2026 Antti Karttunen conjectured that all terms of A388277 are multiples of
`3`, alongside companion questions on the least non-multiple of `3` and on transfer from the
undoubled odd inequality `tau(k) >= num(sigma(k) / k)`.

We disprove Karttunen's conjecture and develop a structural, Diophantine, and quantitative analytic
theory of A388277:

1. `{2, 3}`-closed cyclotomic abundancy crystals and extension laws, yielding a `12`-prime
   `35`-digit counterexample `k_0 = 13251004376149173877215157354043875` (`k_0 = 1 mod 6`, exact
   ratio `tau(2 k_0) / num(sigma(2 k_0) / (2 k_0)) = 7 / 2`, also satisfying `tau(k_0) >=
   num(sigma(k_0) / k_0)`), an independent `15`-prime `46`-digit crystal avoiding `{29, 109, 263,
   4733}` that separates the doubled inequality from the undoubled inequality, a `21`-prime
   `78`-digit crystal in the complementary coprime class `5 mod 6` with ratio `245 / 24 > 10`, and
   five `13`-prime spare-denominator extensions `k_0 * q` (`q in {41, 173, 811, 1051, 1217}`).
2. Complete squarefree and prime-power classifications `{k in A388277 : Squarefree k} = {3}` and
   `{k in A388277 : omega(k) <= 1} = {3}`, complete classification of multiples of `3` with two
   distinct prime factors `{k in A388277 : 3 | k and omega(k) = 2} = {117, 135}`, and exclusion of
   the non-multiple-of-`3` biprime families `p^a * q`, `p * q^b`, and `p^2 * q^b` (`5 <= p < q`).
3. A universal Lifting-the-Exponent bound `q^{v_q(sigma(p^e))} <= max(p + 1, p^{q - 1}) * (e + 1)`
   for all distinct primes `p != q` and `e >= 0`, establishing effective `S`-unit finiteness of
   `{n >= 1 : num(sigma(n) / n) <= tau(n) and primeFactors(n) <= S}` and of
   `{k in A388277 : primeFactors(k) <= S}` for every finite set of primes `S`.
4. An exact doubling transfer theorem characterizing when an odd `k > 1` satisfying
   `num(sigma(k) / k) <= tau(k)` belongs to A388277.
5. An unconditional quantitative upper bound `|{n in [1, X] : num(sigma(n) / n) <= tau(n)}| <=
   C * X / log(log X)` for all `X >= 16`, via exact-prime-divisor divisibility, two-sided Mertens
   estimates, and a second-moment Turan-Kubilius sieve, proving that A388277 has asymptotic natural
   density zero.
-/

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

/-! ### Section 1: Multiplicativity and basic abundancy-numerator identities -/

private lemma coprime_gcd_mul_right {m a b : ℕ} (h : Nat.Coprime m a) :
    Nat.gcd m (a * b) = Nat.gcd m b := by
  rw [Nat.gcd_comm, h.symm.gcd_mul_left_cancel b, Nat.gcd_comm]

private lemma coprime_gcd_mul_left {a m b : ℕ} (h : Nat.Coprime a b) :
    Nat.gcd (a * m) b = Nat.gcd m b :=
  h.gcd_mul_left_cancel m

private lemma gcd_dvd_mul_gcd (d a b : ℕ) :
    Nat.gcd d (a * b) ∣ Nat.gcd d a * Nat.gcd d b := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · set g := Nat.gcd d a
    have hg : 0 < g := Nat.gcd_pos_of_pos_left a hd
    have hdg : d = g * (d / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)).symm
    have hag : a = g * (a / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)).symm
    have hcop : Nat.Coprime (d / g) (a / g) := Nat.coprime_div_gcd_div_gcd hg
    have hlhs : Nat.gcd d (a * b) = g * Nat.gcd (d / g) b := by
      conv_lhs => rw [hdg, hag, mul_assoc, Nat.gcd_mul_left, coprime_gcd_mul_right hcop]
    rw [hlhs]
    have hdd : d / g ∣ d := ⟨g, by linarith [mul_comm g (d / g)]⟩
    exact Nat.mul_dvd_mul_left g
      (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) hdd) (Nat.gcd_dvd_right _ _))

private lemma coprime_gcd_mul_dvd {a b k : ℕ} (h : Nat.Coprime a b) :
    Nat.gcd (a * b) k ∣ Nat.gcd a k * Nat.gcd b k := by
  have _ := h
  rw [Nat.gcd_comm, Nat.gcd_comm a k, Nat.gcd_comm b k]
  exact gcd_dvd_mul_gcd k a b

private lemma coprime_prod_right {α : Type*} {n : ℕ} {s : Finset α} {f : α → ℕ}
    (h : ∀ x ∈ s, Nat.Coprime n (f x)) : Nat.Coprime n (∏ x ∈ s, f x) := by
  revert h
  refine Finset.cons_induction (by simp) (fun a t hat ih h => ?_) s
  rw [Finset.prod_cons]
  exact (h a (Finset.mem_cons_self a t)).mul_right (ih fun x hx => h x (Finset.mem_cons_of_mem hx))

private lemma divisorSum_pos {n : ℕ} (hn : 1 ≤ n) : 0 < divisorSum n := by
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hle : n ≤ divisorSum n :=
    Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hmem
  omega

private lemma self_le_divisorSum {n : ℕ} (hn : 1 ≤ n) : n ≤ divisorSum n :=
  Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)

private lemma self_lt_divisorSum {n : ℕ} (hn : 2 ≤ n) : n < divisorSum n := by
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hn' : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact hn'
  have hle : ∑ d ∈ ({1, n} : Finset ℕ), d ≤ divisorSum n :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair (by omega)] at hle
  omega

private lemma gcd_divisorSum_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Nat.gcd n (divisorSum n) :=
  Nat.gcd_pos_of_pos_left _ (by omega)

private lemma abundancyNum_mul_gcd (n : ℕ) :
    abundancyNum n * Nat.gcd n (divisorSum n) = divisorSum n :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right n (divisorSum n))

private lemma abundancyDen_mul_gcd (n : ℕ) :
    abundancyDen n * Nat.gcd n (divisorSum n) = n :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left n (divisorSum n))

private lemma coprime_abundancyDen_abundancyNum {n : ℕ} (hn : 1 ≤ n) :
    Nat.Coprime (abundancyDen n) (abundancyNum n) :=
  Nat.coprime_div_gcd_div_gcd (gcd_divisorSum_pos hn)

private lemma abundancyNum_le_iff {n t : ℕ} (hn : 1 ≤ n) :
    abundancyNum n ≤ t ↔ divisorSum n ≤ t * Nat.gcd n (divisorSum n) := by
  set g := Nat.gcd n (divisorSum n)
  have hg : 0 < g := gcd_divisorSum_pos hn
  rcases (Nat.gcd_dvd_right n (divisorSum n) : g ∣ divisorSum n) with ⟨q, hq⟩
  have hnum : abundancyNum n = q := by
    change divisorSum n / g = q
    rw [hq, Nat.mul_div_cancel_left _ hg]
  rw [hnum, hq]
  exact ⟨fun h => by rw [mul_comm]; exact Nat.mul_le_mul_right g h,
    fun h => Nat.le_of_mul_le_mul_left (by linarith [mul_comm t g]) hg⟩

private lemma isAbundancyDom_iff {n : ℕ} :
    IsAbundancyDom n ↔ 1 ≤ n ∧ divisorSum n ≤ divisorCount n * Nat.gcd n (divisorSum n) := by
  unfold IsAbundancyDom
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨hn, (abundancyNum_le_iff hn).mp h⟩
  · rintro ⟨hn, h⟩
    exact ⟨hn, (abundancyNum_le_iff hn).mpr h⟩

private lemma isA388277_iff_mul {k : ℕ} :
    IsA388277 k ↔
      Odd k ∧ divisorSum (2 * k) ≤ divisorCount (2 * k) * Nat.gcd (2 * k) (divisorSum (2 * k)) := by
  unfold IsA388277
  constructor
  · rintro ⟨hodd, h⟩
    have hk : 1 ≤ 2 * k := by
      rcases hodd with ⟨m, rfl⟩
      omega
    exact ⟨hodd, (abundancyNum_le_iff hk).mp h⟩
  · rintro ⟨hodd, h⟩
    have hk : 1 ≤ 2 * k := by
      rcases hodd with ⟨m, rfl⟩
      omega
    exact ⟨hodd, (abundancyNum_le_iff hk).mpr h⟩

/-- Equivalence of `abundancyNum` and `abundancyDen` with the reduced rational numerator and
denominator of `σ(n) / n`, and equivalence of `IsA388277` with the cross-multiplied inequality
`σ(2k) ≤ τ(2k) * gcd(2k, σ(2k))` and with `IsAbundancyDom (2k)`. -/
theorem abundancyNum_rat_and_a388277_iff :
    (∀ n : ℕ, 1 ≤ n →
      ((divisorSum n : ℚ) / (n : ℚ)).num = (abundancyNum n : ℤ) ∧
        ((divisorSum n : ℚ) / (n : ℚ)).den = abundancyDen n ∧
        Nat.Coprime (abundancyNum n) (abundancyDen n)) ∧
    (∀ k : ℕ, IsA388277 k ↔
      Odd k ∧
        divisorSum (2 * k) ≤ divisorCount (2 * k) * Nat.gcd (2 * k) (divisorSum (2 * k))) ∧
    (∀ k : ℕ, IsA388277 k ↔ Odd k ∧ IsAbundancyDom (2 * k)) := by
  refine ⟨fun n hn => ?_, fun k => isA388277_iff_mul, fun k => ?_⟩
  · have hcop : Nat.Coprime (abundancyNum n) (abundancyDen n) :=
      (coprime_abundancyDen_abundancyNum hn).symm
    have hden_pos : 0 < abundancyDen n := by
      have h := abundancyDen_mul_gcd n
      rcases Nat.eq_zero_or_pos (abundancyDen n) with h0 | hp
      · rw [h0, zero_mul] at h
        omega
      · exact hp
    have hrat : (divisorSum n : ℚ) / (n : ℚ) = (abundancyNum n : ℚ) / (abundancyDen n : ℚ) := by
      have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hd0 : (abundancyDen n : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
      rw [div_eq_div_iff hn0 hd0]
      have h1 := abundancyNum_mul_gcd n
      have h2 := abundancyDen_mul_gcd n
      have hnat : divisorSum n * abundancyDen n = abundancyNum n * n := by
        calc divisorSum n * abundancyDen n
            = abundancyNum n * Nat.gcd n (divisorSum n) * abundancyDen n := by rw [h1]
          _ = abundancyNum n * (abundancyDen n * Nat.gcd n (divisorSum n)) := by ring
          _ = abundancyNum n * n := by rw [h2]
      exact_mod_cast hnat
    set q : ℚ := (abundancyNum n : ℚ) / (abundancyDen n : ℚ)
    have hq_nonneg : 0 ≤ q := by positivity
    have hq_num_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nonneg
    have hcross_q : (q.num : ℚ) * (abundancyDen n : ℚ) = (abundancyNum n : ℚ) * (q.den : ℚ) := by
      have hd0 : (abundancyDen n : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
      have hqd0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
      have hqd : (q.num : ℚ) / (q.den : ℚ) = (abundancyNum n : ℚ) / (abundancyDen n : ℚ) :=
        Rat.num_div_den q
      exact (div_eq_div_iff hqd0 hd0).mp hqd
    have hcross_z : q.num * (abundancyDen n : ℤ) = (abundancyNum n : ℤ) * (q.den : ℤ) := by
      exact_mod_cast hcross_q
    have hcross_n : q.num.natAbs * abundancyDen n = abundancyNum n * q.den := by
      have hz : ((q.num.natAbs * abundancyDen n : ℕ) : ℤ) =
          ((abundancyNum n * q.den : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Int.natAbs_of_nonneg hq_num_nonneg]
        exact hcross_z
      exact_mod_cast hz
    have hden : q.den = abundancyDen n := by
      have hd1 : q.den ∣ abundancyDen n :=
        q.reduced.symm.dvd_of_dvd_mul_left ⟨abundancyNum n, by linarith⟩
      have hd2 : abundancyDen n ∣ q.den :=
        hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩
      exact Nat.dvd_antisymm hd1 hd2
    have hnum_abs : q.num.natAbs = abundancyNum n :=
      Nat.eq_of_mul_eq_mul_right hden_pos (by rw [hcross_n, hden])
    have hnum : q.num = (abundancyNum n : ℤ) := by
      rw [← Int.natAbs_of_nonneg hq_num_nonneg, hnum_abs]
    rw [hrat]
    exact ⟨hnum, hden, hcop⟩
  · unfold IsA388277 IsAbundancyDom
    constructor
    · rintro ⟨hodd, h⟩
      refine ⟨hodd, ?_, h⟩
      rcases hodd with ⟨m, rfl⟩
      omega
    · rintro ⟨hodd, _, h⟩
      exact ⟨hodd, h⟩

private lemma divisors_mul_bij {a b : ℕ} (h : Nat.Coprime a b) :
    (∀ p ∈ a.divisors ×ˢ b.divisors, p.1 * p.2 ∈ (a * b).divisors) ∧
    (∀ p₁ ∈ a.divisors ×ˢ b.divisors, ∀ p₂ ∈ a.divisors ×ˢ b.divisors,
      p₁.1 * p₁.2 = p₂.1 * p₂.2 → p₁ = p₂) ∧
    (∀ d ∈ (a * b).divisors, ∃ p ∈ a.divisors ×ˢ b.divisors, p.1 * p.2 = d) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    rcases Nat.mem_divisors.mp hx with ⟨hxa, ha0⟩
    rcases Nat.mem_divisors.mp hy with ⟨hyb, hb0⟩
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul hxa hyb, mul_ne_zero ha0 hb0⟩
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨hx₁, hy₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hx₂, hy₂⟩
    have hx₁a := (Nat.mem_divisors.mp hx₁).1
    have hy₁b := (Nat.mem_divisors.mp hy₁).1
    have hx₂a := (Nat.mem_divisors.mp hx₂).1
    have hy₂b := (Nat.mem_divisors.mp hy₂).1
    have hx : x₁ = x₂ := Nat.dvd_antisymm
      ((h.coprime_dvd_left hx₁a |>.coprime_dvd_right hy₂b).dvd_of_dvd_mul_right ⟨y₁, heq.symm⟩)
      ((h.coprime_dvd_left hx₂a |>.coprime_dvd_right hy₁b).dvd_of_dvd_mul_right ⟨y₂, heq⟩)
    subst hx
    have hxpos : 0 < x₁ := Nat.pos_of_mem_divisors hx₁
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hxpos heq)
  · intro d hd
    rcases Nat.mem_divisors.mp hd with ⟨hdab, hab0⟩
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
    refine ⟨(Nat.gcd d a, Nat.gcd d b), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha0⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb0⟩⟩, ?_⟩
    have hc : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
      (h.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
    have hd1 : Nat.gcd d a * Nat.gcd d b ∣ d :=
      hc.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
    have hd2 : d ∣ Nat.gcd d a * Nat.gcd d b := by
      have hg : Nat.gcd d (a * b) = d := Nat.gcd_eq_left hdab
      simpa [hg] using gcd_dvd_mul_gcd d a b
    exact Nat.dvd_antisymm hd1 hd2

private lemma divisorCount_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    divisorCount (a * b) = divisorCount a * divisorCount b := by
  rcases divisors_mul_bij h with ⟨hmem, hinj, hsurj⟩
  unfold divisorCount
  rw [← Finset.card_product]
  exact (Finset.card_bij (fun (p : ℕ × ℕ) _ => p.1 * p.2) hmem hinj
    (fun d hd => by rcases hsurj d hd with ⟨p, hp, he⟩; exact ⟨p, hp, he⟩)).symm

private lemma divisorSum_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    divisorSum (a * b) = divisorSum a * divisorSum b := by
  rcases divisors_mul_bij h with ⟨hmem, hinj, hsurj⟩
  unfold divisorSum
  have hbij : ∑ p ∈ a.divisors ×ˢ b.divisors, p.1 * p.2 = ∑ d ∈ (a * b).divisors, d :=
    Finset.sum_bij (fun (p : ℕ × ℕ) _ => p.1 * p.2) hmem hinj
      (fun d hd => by rcases hsurj d hd with ⟨p, hp, he⟩; exact ⟨p, hp, he⟩) (fun _ _ => rfl)
  rw [← hbij, Finset.sum_product, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum b.divisors (fun y => y) x).symm

private lemma divisorCount_one : divisorCount 1 = 1 := by
  simp [divisorCount]

private lemma divisorSum_one : divisorSum 1 = 1 := by
  simp [divisorSum]

private lemma divisorCount_two : divisorCount 2 = 2 := by
  have h : (2 : ℕ).divisors = {1, 2} := Nat.Prime.divisors Nat.prime_two
  simp [divisorCount, h]

private lemma divisorSum_two : divisorSum 2 = 3 := by
  have h : (2 : ℕ).divisors = {1, 2} := Nat.Prime.divisors Nat.prime_two
  simp [divisorSum, h]

private lemma divisorCount_prime_pow {p e : ℕ} (hp : p.Prime) :
    divisorCount (p ^ e) = e + 1 := by
  simp [divisorCount, Nat.divisors_prime_pow hp]

private lemma divisorSum_prime_pow {p e : ℕ} (hp : p.Prime) :
    divisorSum (p ^ e) = ∑ j ∈ Finset.range (e + 1), p ^ j := by
  simp [divisorSum, Nat.divisors_prime_pow hp]

private lemma divisorCount_prime {p : ℕ} (hp : p.Prime) : divisorCount p = 2 := by
  simpa using divisorCount_prime_pow (e := 1) hp

private lemma divisorSum_prime {p : ℕ} (hp : p.Prime) : divisorSum p = p + 1 := by
  rw [show p = p ^ 1 from (pow_one p).symm, divisorSum_prime_pow hp]
  simp [Finset.sum_range_succ, add_comm]

private lemma geom_sum_nat (p e : ℕ) :
    (p - 1) * (∑ j ∈ Finset.range (e + 1), p ^ j) = p ^ (e + 1) - 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [zero_pow (Nat.succ_ne_zero e)]
  · induction e with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp
      have hmul : (p - 1) * p ^ (k + 1) = p ^ (k + 1) * p - p ^ (k + 1) := by
        rw [Nat.sub_mul, one_mul, mul_comm p (p ^ (k + 1))]
      have hle : p ^ (k + 1) ≤ p ^ (k + 1) * p := Nat.le_mul_of_pos_right _ hp
      rw [hmul, show p ^ (k + 1 + 1) = p ^ (k + 1) * p from pow_succ p (k + 1)]
      omega

private lemma divisorSum_prime_pow_geom {p e : ℕ} (hp : p.Prime) :
    (p - 1) * divisorSum (p ^ e) = p ^ (e + 1) - 1 := by
  rw [divisorSum_prime_pow hp]
  exact geom_sum_nat p e

private lemma divisorSum_prime_pow_eq {p e s : ℕ} (hp : p.Prime)
    (hs : (p - 1) * s = p ^ (e + 1) - 1) :
    divisorSum (p ^ e) = s := by
  have hp1 : 0 < p - 1 := by
    have h2 := hp.two_le
    omega
  apply Nat.eq_of_mul_eq_mul_left hp1
  rw [divisorSum_prime_pow_geom hp, hs]

private lemma coprime_prime_divisorSum_prime_pow {p e : ℕ} (hp : p.Prime) :
    Nat.Coprime p (divisorSum (p ^ e)) := by
  rw [divisorSum_prime_pow hp]
  have hmod : (∑ j ∈ Finset.range (e + 1), p ^ j) % p = 1 % p := by
    induction e with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih]
      have h0 : p ^ (k + 1) % p = 0 := by
        rw [pow_succ']
        exact Nat.mul_mod_right _ _
      rw [h0, add_zero, Nat.mod_mod]
  rw [hp.coprime_iff_not_dvd]
  intro hdvd
  have h0 : (∑ j ∈ Finset.range (e + 1), p ^ j) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [h0, Nat.mod_eq_of_lt hp.one_lt] at hmod
  omega

private lemma pow_lt_divisorSum_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p ^ e < divisorSum (p ^ e) :=
  self_lt_divisorSum (by
    calc 2 ≤ p ^ 1 := by simpa using hp.two_le
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he)

private lemma divisorSum_prime_pow_odd_iff {p e : ℕ} (hp : p.Prime) (hpo : p ≠ 2) :
    Odd (divisorSum (p ^ e)) ↔ Even e := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hpo
    · exact h
  rw [divisorSum_prime_pow hp]
  have hmod : (∑ j ∈ Finset.range (e + 1), p ^ j) % 2 = (e + 1) % 2 := by
    induction e with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih]
      have hpk : p ^ (k + 1) % 2 = 1 := by
        clear ih
        induction k with
        | zero => simpa using hp_odd
        | succ m ihm =>
          rw [pow_succ, Nat.mul_mod, ihm, hp_odd]
      rw [hpk]
      omega
  rw [Nat.odd_iff, Nat.even_iff, hmod]
  omega

private lemma divisorCount_two_mul_odd {k : ℕ} (hk : Odd k) :
    divisorCount (2 * k) = 2 * divisorCount k := by
  have hcop : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rcases hk with ⟨m, rfl⟩
    omega)
  rw [divisorCount_mul_of_coprime hcop, divisorCount_two]

private lemma divisorSum_two_mul_odd {k : ℕ} (hk : Odd k) :
    divisorSum (2 * k) = 3 * divisorSum k := by
  have hcop : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rcases hk with ⟨m, rfl⟩
    omega)
  rw [divisorSum_mul_of_coprime hcop, divisorSum_two]

private lemma odd_pos {k : ℕ} (hk : Odd k) : 1 ≤ k := by
  rcases hk with ⟨m, rfl⟩
  omega

private lemma divisorSum_odd_iff_isSquare {k : ℕ} (hk : Odd k) :
    Odd (divisorSum k) ↔ IsSquare k := by
  have hk0 : k ≠ 0 := by
    have h := odd_pos hk
    omega
  have hprod : k.factorization.prod (fun p e => p ^ e) = k := Nat.prod_factorization_pow_eq_self hk0
  have hsum : divisorSum k =
      ∏ p ∈ k.primeFactors, divisorSum (p ^ k.factorization p) := by
    conv_lhs => rw [← hprod]
    rw [Finsupp.prod, Nat.support_factorization]
    have hall : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
        divisorSum (∏ p ∈ s, p ^ k.factorization p) =
          ∏ p ∈ s, divisorSum (p ^ k.factorization p) := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => simp [divisorSum_one]
      | cons p t hpt ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        have hp : p.Prime := hs p (Finset.mem_cons_self p t)
        have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_cons_of_mem hq)
        have hcop : Nat.Coprime (p ^ k.factorization p) (∏ q ∈ t, q ^ k.factorization q) := by
          refine coprime_prod_right fun q hq => ?_
          have hq' : q.Prime := ht q hq
          have hne : p ≠ q := fun heq => hpt (heq ▸ hq)
          exact ((Nat.coprime_primes hp hq').mpr hne).pow _ _
        rw [divisorSum_mul_of_coprime hcop, ih ht]
    exact hall k.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have h2not : ∀ p ∈ k.primeFactors, p ≠ 2 := by
    intro p hp h2
    subst h2
    have hd : 2 ∣ k := Nat.dvd_of_mem_primeFactors hp
    rcases hk with ⟨m, rfl⟩
    omega
  have hodd_prod : Odd (∏ p ∈ k.primeFactors, divisorSum (p ^ k.factorization p)) ↔
      ∀ p ∈ k.primeFactors, Odd (divisorSum (p ^ k.factorization p)) := by
    induction k.primeFactors using Finset.cons_induction with
    | empty => simp
    | cons p t hpt ih =>
      rw [Finset.prod_cons, Nat.odd_mul, ih, Finset.forall_mem_cons]
  rw [hsum, hodd_prod]
  constructor
  · intro hall
    have heven : ∀ p : ℕ, Even (k.factorization p) := by
      intro p
      by_cases hmem : p ∈ k.primeFactors
      · have hp : p.Prime := Nat.prime_of_mem_primeFactors hmem
        exact (divisorSum_prime_pow_odd_iff hp (h2not p hmem)).mp (hall p hmem)
      · have h0 : k.factorization p = 0 := by
          rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hmem
          exact hmem
        simp [h0]
    refine ⟨∏ p ∈ k.primeFactors, p ^ (k.factorization p / 2), ?_⟩
    rw [← Finset.prod_mul_distrib]
    conv_lhs => rw [← hprod, Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_add]
    congr 1
    rcases heven p with ⟨r, hr⟩
    omega
  · rintro ⟨m, rfl⟩ p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := h2not p hp
    rw [divisorSum_prime_pow_odd_iff hp' hp2]
    have hm0 : m ≠ 0 := fun h => by simp [h] at hk0
    rw [Nat.factorization_mul hm0 hm0, Finsupp.add_apply]
    exact ⟨m.factorization p, rfl⟩

private lemma divisorCount_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    divisorCount n = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  have hprod : n.factorization.prod (fun p e => p ^ e) = n := Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← hprod]
  rw [Finsupp.prod, Nat.support_factorization]
  have hall : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      divisorCount (∏ p ∈ s, p ^ n.factorization p) =
        ∏ p ∈ s, (n.factorization p + 1) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp [divisorCount_one]
    | cons p t hpt ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have hp : p.Prime := hs p (Finset.mem_cons_self p t)
      have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_cons_of_mem hq)
      have hcop : Nat.Coprime (p ^ n.factorization p) (∏ q ∈ t, q ^ n.factorization q) := by
        refine coprime_prod_right fun q hq => ?_
        exact ((Nat.coprime_primes hp (ht q hq)).mpr (fun h => hpt (h ▸ hq))).pow _ _
      rw [divisorCount_mul_of_coprime hcop, divisorCount_prime_pow hp, ih ht]
  exact hall n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma divisorSum_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    divisorSum n = ∏ p ∈ n.primeFactors, divisorSum (p ^ n.factorization p) := by
  have hprod : n.factorization.prod (fun p e => p ^ e) = n := Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← hprod]
  rw [Finsupp.prod, Nat.support_factorization]
  have hall : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      divisorSum (∏ p ∈ s, p ^ n.factorization p) =
        ∏ p ∈ s, divisorSum (p ^ n.factorization p) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp [divisorSum_one]
    | cons p t hpt ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have hp : p.Prime := hs p (Finset.mem_cons_self p t)
      have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_cons_of_mem hq)
      have hcop : Nat.Coprime (p ^ n.factorization p) (∏ q ∈ t, q ^ n.factorization q) := by
        refine coprime_prod_right fun q hq => ?_
        exact ((Nat.coprime_primes hp (ht q hq)).mpr (fun h => hpt (h ▸ hq))).pow _ _
      rw [divisorSum_mul_of_coprime hcop, ih ht]
  exact hall n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma factorization_abundancyNum {n p : ℕ} (hn : 1 ≤ n) :
    (abundancyNum n).factorization p =
      (divisorSum n).factorization p - n.factorization p := by
  have hn0 : n ≠ 0 := by omega
  have hs0 : divisorSum n ≠ 0 := (divisorSum_pos hn).ne'
  rw [abundancyNum, Nat.factorization_div (Nat.gcd_dvd_right n (divisorSum n)),
    Finsupp.tsub_apply, Nat.factorization_gcd hn0 hs0, Finsupp.inf_apply]
  omega

private lemma abundancyNum_pos {n : ℕ} (hn : 1 ≤ n) : 0 < abundancyNum n := by
  have h := abundancyNum_mul_gcd n
  have hs := divisorSum_pos hn
  rcases Nat.eq_zero_or_pos (abundancyNum n) with h0 | hp
  · rw [h0, zero_mul] at h
    omega
  · exact hp

/-! ### Section 2: `{2, 3}`-closed cyclotomic abundancy crystals and extensions -/

/-- Exact abundancy-numerator closed form for `{2, 3}`-closed odd non-multiples of `3`, together
with prime-cancellation monotonicity (when a prime `p ≥ 5` divides `σ(k)` without dividing `k`) and
the exact spare-denominator extension identity (when a prime `q ≥ 5` outside `k` and `σ(k)` has
`q + 1 = m * d` for an even `m` and a divisor `d` of `abundancyDen k`). -/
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
  refine ⟨?_, ?_, ?_⟩
  · intro k hk h3 hclosed
    have hk1 : 1 ≤ k := odd_pos hk
    have hk2 : ¬ 2 ∣ k := by
      rcases hk with ⟨r, rfl⟩
      omega
    have hfk2 : k.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hk2
    have hfk3 : k.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3
    have hnum1 : abundancyNum k =
        2 ^ ((divisorSum k).factorization 2) * 3 ^ ((divisorSum k).factorization 3) := by
      apply Nat.eq_of_factorization_eq (abundancyNum_pos hk1).ne' (by positivity)
      intro q
      rw [factorization_abundancyNum hk1, Nat.factorization_mul (by positivity) (by positivity),
        Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
        Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
      by_cases hqp : q.Prime
      · by_cases hq2 : q = 2
        · subst hq2
          simp [hfk2, Nat.Prime.factorization_self Nat.prime_two,
            Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by norm_num)]
        · by_cases hq3 : q = 3
          · subst hq3
            have h3p : Nat.Prime 3 := by norm_num
            simp [hfk3, Nat.Prime.factorization_self h3p,
              Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by norm_num)]
          · have hq5 : 5 ≤ q := by
              have h2le := hqp.two_le
              have hq4 : q ≠ 4 := fun h4 => by
                subst h4
                exact (by norm_num : ¬ Nat.Prime 4) hqp
              omega
            have hle := hclosed q hqp hq5
            have h0a : (2 : ℕ).factorization q = 0 :=
              Nat.factorization_eq_zero_of_not_dvd (fun hd => by
                have := Nat.le_of_dvd (by norm_num) hd; omega)
            have h0b : (3 : ℕ).factorization q = 0 :=
              Nat.factorization_eq_zero_of_not_dvd (fun hd => by
                have := Nat.le_of_dvd (by norm_num) hd; omega)
            rw [h0a, h0b]
            omega
      · simp [Nat.factorization_eq_zero_of_not_prime _ hqp]
    have hnum2 : abundancyNum (2 * k) =
        2 ^ ((divisorSum k).factorization 2 - 1) *
          3 ^ ((divisorSum k).factorization 3 + 1) := by
      have h2k1 : 1 ≤ 2 * k := by omega
      have h2k0 : k ≠ 0 := by omega
      have hs0 : divisorSum k ≠ 0 := (divisorSum_pos hk1).ne'
      apply Nat.eq_of_factorization_eq (abundancyNum_pos h2k1).ne' (by positivity)
      intro q
      rw [factorization_abundancyNum h2k1, divisorSum_two_mul_odd hk,
        Nat.factorization_mul (by norm_num) hs0, Nat.factorization_mul (by norm_num) h2k0,
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.factorization_pow, Nat.factorization_pow,
        Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
      have h3p : Nat.Prime 3 := by norm_num
      by_cases hqp : q.Prime
      · by_cases hq2 : q = 2
        · subst hq2
          simp [hfk2, Nat.Prime.factorization_self Nat.prime_two,
            Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by norm_num)]
        · by_cases hq3 : q = 3
          · subst hq3
            simp [hfk3, Nat.Prime.factorization_self h3p,
              Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by norm_num)]
            omega
          · have hq5 : 5 ≤ q := by
              have h2le := hqp.two_le
              have hq4 : q ≠ 4 := fun h4 => by
                subst h4
                exact (by norm_num : ¬ Nat.Prime 4) hqp
              omega
            have hle := hclosed q hqp hq5
            have h0a : (2 : ℕ).factorization q = 0 :=
              Nat.factorization_eq_zero_of_not_dvd (fun hd => by
                have := Nat.le_of_dvd (by norm_num) hd; omega)
            have h0b : (3 : ℕ).factorization q = 0 :=
              Nat.factorization_eq_zero_of_not_dvd (fun hd => by
                have := Nat.le_of_dvd (by norm_num) hd; omega)
            rw [h0a, h0b]
            omega
      · simp [Nat.factorization_eq_zero_of_not_prime _ hqp]
    exact ⟨hnum1, hnum2⟩
  · intro k p hk _h3 hp hp5 hps hpk
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have hkp_odd : Odd (k * p) := hk.mul hp_odd
    have hcop_2kp : Nat.Coprime (2 * k) p :=
      (hp.coprime_iff_not_dvd.mpr (fun hd => by
        rcases hp.dvd_mul.mp hd with h2 | hkd
        · have := Nat.le_of_dvd (by norm_num) h2; omega
        · exact hpk hkd)).symm
    have htc : divisorCount (2 * (k * p)) = 2 * divisorCount (2 * k) := by
      rw [← mul_assoc, divisorCount_mul_of_coprime hcop_2kp, divisorCount_prime hp, mul_comm]
    have hts : divisorSum (2 * (k * p)) = divisorSum (2 * k) * (p + 1) := by
      rw [← mul_assoc, divisorSum_mul_of_coprime hcop_2kp, divisorSum_prime hp]
    have hps2 : p ∣ divisorSum (2 * k) := by
      rw [divisorSum_two_mul_odd hk]
      exact dvd_mul_of_dvd_right hps 3
    have hgcd_dvd : p * Nat.gcd (2 * k) (divisorSum (2 * k)) ∣
        Nat.gcd (2 * (k * p)) (divisorSum (2 * (k * p))) := by
      have hcop_pg : Nat.Coprime p (Nat.gcd (2 * k) (divisorSum (2 * k))) :=
        hcop_2kp.symm.coprime_dvd_right (Nat.gcd_dvd_left _ _)
      refine hcop_pg.mul_dvd_of_dvd_of_dvd ?_ ?_
      · exact Nat.dvd_gcd (by rw [← mul_assoc]; exact dvd_mul_left p (2 * k))
          (by rw [hts]; exact dvd_mul_of_dvd_left hps2 (p + 1))
      · exact Nat.dvd_gcd
          (by rw [← mul_assoc]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) p)
          (by rw [hts]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) (p + 1))
    have hk1 : 1 ≤ k := odd_pos hk
    have hgcd_pos : 0 < Nat.gcd (2 * (k * p)) (divisorSum (2 * (k * p))) :=
      gcd_divisorSum_pos (by nlinarith)
    have hgcd_le : p * Nat.gcd (2 * k) (divisorSum (2 * k)) ≤
        Nat.gcd (2 * (k * p)) (divisorSum (2 * (k * p))) :=
      Nat.le_of_dvd hgcd_pos hgcd_dvd
    have hnum_ineq : p * abundancyNum (2 * (k * p)) ≤ (p + 1) * abundancyNum (2 * k) := by
      have h1 := abundancyNum_mul_gcd (2 * (k * p))
      have h2 := abundancyNum_mul_gcd (2 * k)
      have hg0 : 0 < Nat.gcd (2 * k) (divisorSum (2 * k)) := gcd_divisorSum_pos (by omega)
      refine Nat.le_of_mul_le_mul_right ?_ hg0
      calc p * abundancyNum (2 * (k * p)) * Nat.gcd (2 * k) (divisorSum (2 * k))
          = abundancyNum (2 * (k * p)) * (p * Nat.gcd (2 * k) (divisorSum (2 * k))) := by ring
        _ ≤ abundancyNum (2 * (k * p)) *
              Nat.gcd (2 * (k * p)) (divisorSum (2 * (k * p))) :=
            Nat.mul_le_mul_left _ hgcd_le
        _ = divisorSum (2 * (k * p)) := h1
        _ = divisorSum (2 * k) * (p + 1) := hts
        _ = abundancyNum (2 * k) * Nat.gcd (2 * k) (divisorSum (2 * k)) * (p + 1) := by rw [h2]
        _ = (p + 1) * abundancyNum (2 * k) * Nat.gcd (2 * k) (divisorSum (2 * k)) := by ring
    refine ⟨htc, hnum_ineq, fun hmem => ?_⟩
    have hle : abundancyNum (2 * k) ≤ divisorCount (2 * k) := hmem.2
    have h53 : 5 * abundancyNum (2 * (k * p)) ≤ 3 * divisorCount (2 * (k * p)) := by
      rw [htc]
      have hmul5 : 5 * (p * abundancyNum (2 * (k * p))) ≤
          5 * ((p + 1) * divisorCount (2 * k)) := by
        calc 5 * (p * abundancyNum (2 * (k * p)))
            ≤ 5 * ((p + 1) * abundancyNum (2 * k)) := Nat.mul_le_mul_left 5 hnum_ineq
          _ ≤ 5 * ((p + 1) * divisorCount (2 * k)) :=
              Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left (p + 1) hle)
      have h5p : 5 * (p + 1) ≤ 6 * p := by omega
      have hstep : 5 * ((p + 1) * divisorCount (2 * k)) ≤ p * (6 * divisorCount (2 * k)) := by
        calc 5 * ((p + 1) * divisorCount (2 * k))
            = 5 * (p + 1) * divisorCount (2 * k) := by ring
          _ ≤ 6 * p * divisorCount (2 * k) := Nat.mul_le_mul_right _ h5p
          _ = p * (6 * divisorCount (2 * k)) := by ring
      have htot : p * (5 * abundancyNum (2 * (k * p))) ≤ p * (6 * divisorCount (2 * k)) := by
        linarith
      have hfin := Nat.le_of_mul_le_mul_left htot (show 0 < p by omega)
      omega
    exact ⟨⟨hkp_odd, by omega⟩, h53⟩
  · intro k q d m hk h3 h2s hq hq5 hqk hqs hd hm2 _hm_ge hcop_m hq1
    have hk1 : 1 ≤ k := odd_pos hk
    have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
    have hkq_odd : Odd (k * q) := hk.mul hq_odd
    have hcop_2kq : Nat.Coprime (2 * k) q :=
      (hq.coprime_iff_not_dvd.mpr (fun hd' => by
        rcases hq.dvd_mul.mp hd' with h2 | hkd
        · have := Nat.le_of_dvd (by norm_num) h2; omega
        · exact hqk hkd)).symm
    have htc : divisorCount (2 * (k * q)) = 2 * divisorCount (2 * k) := by
      rw [← mul_assoc, divisorCount_mul_of_coprime hcop_2kq, divisorCount_prime hq, mul_comm]
    have hts : divisorSum (2 * (k * q)) = 3 * divisorSum k * (m * d) := by
      rw [← mul_assoc, divisorSum_mul_of_coprime hcop_2kq, divisorSum_prime hq,
        divisorSum_two_mul_odd hk, hq1]
    set g := Nat.gcd k (divisorSum k)
    set D := abundancyDen k
    set N := abundancyNum k
    have hkg : D * g = k := abundancyDen_mul_gcd k
    have hsg : N * g = divisorSum k := abundancyNum_mul_gcd k
    have hcop_DN : Nat.Coprime D N := coprime_abundancyDen_abundancyNum hk1
    have hcop_2k3 : Nat.Coprime (2 * k) 3 := by
      have h3p : Nat.Prime 3 := by norm_num
      refine (h3p.coprime_iff_not_dvd.mpr fun hd' => ?_).symm
      rcases h3p.dvd_mul.mp hd' with h2 | hkd
      · omega
      · exact h3 hkd
    have hgcd_2k : Nat.gcd (2 * k) (divisorSum (2 * k)) = 2 * g := by
      rw [divisorSum_two_mul_odd hk, coprime_gcd_mul_right hcop_2k3]
      rcases h2s with ⟨s', hs'⟩
      rw [hs']
      have hcop_k2 : Nat.Coprime k 2 := by
        rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
        rcases hk with ⟨r, rfl⟩
        omega
      calc Nat.gcd (2 * k) (2 * s')
          = 2 * Nat.gcd k s' := Nat.gcd_mul_left 2 k s'
        _ = 2 * Nat.gcd k (2 * s') := by rw [coprime_gcd_mul_right hcop_k2]
        _ = 2 * g := by rw [← hs']
    have hgcd_2kq : Nat.gcd (2 * (k * q)) (divisorSum (2 * (k * q))) = 2 * g * d := by
      have hcop_q_rhs : Nat.Coprime q (3 * divisorSum k * (m * d)) := by
        rw [hq.coprime_iff_not_dvd]
        intro hdvd
        rcases hq.dvd_mul.mp hdvd with h1 | h2
        · rcases hq.dvd_mul.mp h1 with h3q | hsq
          · have := Nat.le_of_dvd (by norm_num) h3q; omega
          · exact hqs hsq
        · rw [← hq1] at h2
          have h1q : q ∣ 1 := by
            have := (Nat.dvd_add_right (dvd_refl q)).mp h2
            exact this
          have := Nat.le_of_dvd (by norm_num) h1q
          omega
      have hcop_2k_3 : Nat.Coprime (2 * k) 3 := hcop_2k3
      rw [hts, ← mul_assoc, mul_comm (2 * k) q]
      have hstep1 : Nat.gcd (q * (2 * k)) (3 * divisorSum k * (m * d)) =
          Nat.gcd (2 * k) (3 * divisorSum k * (m * d)) :=
        coprime_gcd_mul_left hcop_q_rhs
      rw [hstep1, mul_assoc 3, coprime_gcd_mul_right hcop_2k_3]
      set D' := D / d
      have hdD : d * D' = D := Nat.mul_div_cancel' hd
      have h2N : 2 ∣ N := by
        have hg_odd : ¬ 2 ∣ g := fun h2g => by
          have h2k : 2 ∣ k := dvd_trans h2g (Nat.gcd_dvd_left _ _)
          rcases hk with ⟨r, rfl⟩
          omega
        have h2Ng : 2 ∣ N * g := hsg ▸ h2s
        exact (Nat.prime_two.dvd_mul.mp h2Ng).resolve_right hg_odd
      have hcop_D'_2 : Nat.Coprime D' 2 := by
        rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
        intro h2D'
        have h2k : 2 ∣ k := by
          rw [← hkg, ← hdD]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2D' d) g
        rcases hk with ⟨r, rfl⟩
        omega
      have hcop_D'_N : Nat.Coprime D' N :=
        hcop_DN.coprime_dvd_left ⟨d, by rw [← hdD, mul_comm]⟩
      have hcop_D'_m : Nat.Coprime D' m := hcop_m.symm
      rcases h2N with ⟨N', hN'⟩
      have hcop_D'_N' : Nat.Coprime D' N' :=
        hcop_D'_N.coprime_dvd_right ⟨2, by rw [hN', mul_comm]⟩
      have hcop_tot : Nat.Coprime D' (N' * m) := hcop_D'_N'.mul_right hcop_D'_m
      have hlhs : 2 * k = (2 * g * d) * D' := by
        calc 2 * k = 2 * (D * g) := by rw [hkg]
          _ = 2 * (d * D' * g) := by rw [hdD]
          _ = (2 * g * d) * D' := by ring
      have hrhs : divisorSum k * (m * d) = (2 * g * d) * (N' * m) := by
        calc divisorSum k * (m * d) = N * g * (m * d) := by rw [hsg]
          _ = 2 * N' * g * (m * d) := by rw [hN']
          _ = (2 * g * d) * (N' * m) := by ring
      rw [hlhs, hrhs, Nat.gcd_mul_left, hcop_tot.gcd_eq_one, mul_one]
    have hnum_eq : abundancyNum (2 * (k * q)) = m * abundancyNum (2 * k) := by
      have hgpos : 0 < g := gcd_divisorSum_pos hk1
      have hdpos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | hp
        · simp at hq1
        · exact hp
      rw [abundancyNum, hgcd_2kq, hts]
      have h2k_eq : 3 * divisorSum k = abundancyNum (2 * k) * (2 * g) := by
        rw [← divisorSum_two_mul_odd hk, ← hgcd_2k]
        exact (abundancyNum_mul_gcd (2 * k)).symm
      rw [h2k_eq, show abundancyNum (2 * k) * (2 * g) * (m * d) =
          (m * abundancyNum (2 * k)) * (2 * g * d) by ring,
        Nat.mul_div_cancel _ (by positivity)]
    refine ⟨htc, hnum_eq, fun hcond => ⟨hkq_odd, ?_⟩⟩
    rw [htc, hnum_eq]
    exact hcond

/-! ### Section 3: Explicit counterexample crystals and refutation of the conjecture -/

private lemma append_prime_pow {m p e t s sp c : ℕ}
    (hm : 1 ≤ m) (hp : p.Prime) (he : 1 ≤ e) (hnd : ¬ p ∣ m)
    (ht : divisorCount m = t) (hs : divisorSum m = s)
    (hsp : (p - 1) * sp = p ^ (e + 1) - 1) (hc : m.primeFactors.card = c) :
    1 ≤ m * p ^ e ∧
      divisorCount (m * p ^ e) = t * (e + 1) ∧
      divisorSum (m * p ^ e) = s * sp ∧
      (m * p ^ e).primeFactors.card = c + 1 := by
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
  have hcop : Nat.Coprime m (p ^ e) := (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right e
  have hm0 : m ≠ 0 := by omega
  have hpf : (m * p ^ e).primeFactors = insert p m.primeFactors := by
    rw [hcop.primeFactors_mul, Nat.primeFactors_prime_pow (by omega) hp,
      Finset.union_comm, Finset.singleton_union]
  have hpnot : p ∉ m.primeFactors := fun hmem => hnd (Nat.dvd_of_mem_primeFactors hmem)
  refine ⟨Nat.mul_pos hm hpe_pos, ?_, ?_, ?_⟩
  · rw [divisorCount_mul_of_coprime hcop, ht, divisorCount_prime_pow hp]
  · rw [divisorSum_mul_of_coprime hcop, hs, divisorSum_prime_pow_eq hp hsp]
  · rw [hpf, Finset.card_insert_of_notMem hpnot, hc]

private lemma abundancy_from_factor {n g num den : ℕ}
    (hg : 0 < g) (hs : divisorSum n = num * g) (hn : n = den * g) (hcop : Nat.Coprime den num) :
    abundancyNum n = num ∧ abundancyDen n = den := by
  have hgcd : Nat.gcd n (divisorSum n) = g := by
    rw [hs, hn, mul_comm den g, mul_comm num g, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  exact ⟨by rw [abundancyNum, hgcd, hs, Nat.mul_div_cancel _ hg],
    by rw [abundancyDen, hgcd, hn, Nat.mul_div_cancel _ hg]⟩

private lemma crystalMinimal_stats :
    divisorCount crystalMinimal = 290304 ∧
      abundancyNum crystalMinimal = 110592 ∧
      abundancyDen crystalMinimal = 53389 ∧
      divisorCount (2 * crystalMinimal) = 580608 ∧
      abundancyNum (2 * crystalMinimal) = 165888 ∧
      abundancyDen (2 * crystalMinimal) = 53389 ∧
      crystalMinimal.primeFactors.card = 12 ∧
      Odd crystalMinimal ∧
      crystalMinimal % 6 = 1 ∧
      2 ∣ divisorSum crystalMinimal ∧
      (∀ q : ℕ, q.Prime → 5 ≤ q → ¬ q ∣ crystalMinimal → ¬ q ∣ divisorSum crystalMinimal) := by
  have s0 : 1 ≤ (1 : ℕ) ∧ divisorCount 1 = 1 ∧ divisorSum 1 = 1 ∧
      (1 : ℕ).primeFactors.card = 0 := ⟨le_rfl, divisorCount_one, divisorSum_one, by simp⟩
  have s1 := append_prime_pow s0.1 (p := 5) (e := 3) (sp := 156)
    (by norm_num) (by norm_num) (by norm_num) s0.2.1 s0.2.2.1 (by norm_num) s0.2.2.2
  have s2 := append_prime_pow s1.1 (p := 7) (e := 6) (sp := 137257)
    (by norm_num) (by norm_num) (by norm_num) s1.2.1 s1.2.2.1 (by norm_num) s1.2.2.2
  have s3 := append_prime_pow s2.1 (p := 11) (e := 2) (sp := 133)
    (by norm_num) (by norm_num) (by norm_num) s2.2.1 s2.2.2.1 (by norm_num) s2.2.2.2
  have s4 := append_prime_pow s3.1 (p := 13) (e := 3) (sp := 2380)
    (by norm_num) (by norm_num) (by norm_num) s3.2.1 s3.2.2.1 (by norm_num) s3.2.2.2
  have s5 := append_prime_pow s4.1 (p := 17) (e := 2) (sp := 307)
    (by norm_num) (by norm_num) (by norm_num) s4.2.1 s4.2.2.1 (by norm_num) s4.2.2.2
  have s6 := append_prime_pow s5.1 (p := 19) (e := 1) (sp := 20)
    (by norm_num) (by norm_num) (by norm_num) s5.2.1 s5.2.2.1 (by norm_num) s5.2.2.2
  have s7 := append_prime_pow s6.1 (p := 29) (e := 2) (sp := 871)
    (by norm_num) (by norm_num) (by norm_num) s6.2.1 s6.2.2.1 (by norm_num) s6.2.2.2
  have s8 := append_prime_pow s7.1 (p := 67) (e := 1) (sp := 68)
    (by norm_num) (by norm_num) (by norm_num) s7.2.1 s7.2.2.1 (by norm_num) s7.2.2.2
  have s9 := append_prime_pow s8.1 (p := 109) (e := 1) (sp := 110)
    (by norm_num) (by norm_num) (by norm_num) s8.2.1 s8.2.2.1 (by norm_num) s8.2.2.2
  have s10 := append_prime_pow s9.1 (p := 263) (e := 2) (sp := 69433)
    (by norm_num) (by norm_num) (by norm_num) s9.2.1 s9.2.2.1 (by norm_num) s9.2.2.2
  have s11 := append_prime_pow s10.1 (p := 307) (e := 1) (sp := 308)
    (by norm_num) (by norm_num) (by norm_num) s10.2.1 s10.2.2.1 (by norm_num) s10.2.2.2
  have s12 := append_prime_pow s11.1 (p := 4733) (e := 1) (sp := 4734)
    (by norm_num) (by norm_num) (by norm_num) s11.2.1 s11.2.2.1 (by norm_num) s11.2.2.2
  have hkeq : 1 * 5 ^ 3 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 ^ 2 * 19 ^ 1 * 29 ^ 2 * 67 ^ 1 *
      109 ^ 1 * 263 ^ 2 * 307 ^ 1 * 4733 ^ 1 = crystalMinimal := by
    unfold crystalMinimal
    norm_num
  have htc1 : divisorCount crystalMinimal = 290304 := by
    rw [← hkeq, s12.2.1]
  set g0 : ℕ := 5 ^ 3 * 7 ^ 5 * 11 ^ 2 * 13 ^ 3 * 17 ^ 2 * 19 * 29 * 67 * 109 * 263 * 307 * 4733
  have hg0 : 0 < g0 := by positivity
  have hsum1 : divisorSum crystalMinimal = 110592 * g0 := by
    rw [← hkeq, s12.2.2.1]
    ring
  have hkfac : crystalMinimal = 53389 * g0 := by
    unfold crystalMinimal
    ring
  have hcard : crystalMinimal.primeFactors.card = 12 := by
    rw [← hkeq, s12.2.2.2]
  have hmod6 : crystalMinimal % 6 = 1 := by
    unfold crystalMinimal
    norm_num
  have hodd : Odd crystalMinimal := by
    rw [Nat.odd_iff]
    omega
  have hab1 := abundancy_from_factor hg0 hsum1 hkfac (by norm_num)
  have hsum2 : divisorSum (2 * crystalMinimal) = 165888 * (2 * g0) := by
    rw [divisorSum_two_mul_odd hodd, hsum1]
    ring
  have h2kfac : 2 * crystalMinimal = 53389 * (2 * g0) := by
    rw [hkfac]
    ring
  have hab2 := abundancy_from_factor (show 0 < 2 * g0 by positivity) hsum2 h2kfac (by norm_num)
  have htc2 : divisorCount (2 * crystalMinimal) = 580608 := by
    rw [divisorCount_two_mul_odd hodd, htc1]
  refine ⟨htc1, hab1.1, hab1.2, htc2, hab2.1, hab2.2, hcard, hodd, hmod6, ?_, ?_⟩
  · rw [hsum1]
    exact ⟨55296 * g0, by ring⟩
  · intro q hqp hq5 hqnk hqs
    rw [hsum1] at hqs
    rcases hqp.dvd_mul.mp hqs with h110 | hg
    · have h110' : (110592 : ℕ) = 2 ^ 12 * 3 ^ 3 := by norm_num
      rw [h110'] at h110
      rcases hqp.dvd_mul.mp h110 with h2 | h3
      · have := Nat.le_of_dvd (by norm_num) (hqp.dvd_of_dvd_pow h2); omega
      · have := Nat.le_of_dvd (by norm_num) (hqp.dvd_of_dvd_pow h3); omega
    · exact hqnk (hkfac ▸ dvd_mul_of_dvd_right hg 53389)

private lemma crystalSeparating_stats :
    divisorCount crystalSeparating = 3359232 ∧
      abundancyNum crystalSeparating = 3981312 ∧
      abundancyDen crystalSeparating = 1898285 ∧
      divisorCount (2 * crystalSeparating) = 6718464 ∧
      abundancyNum (2 * crystalSeparating) = 5971968 ∧
      abundancyDen (2 * crystalSeparating) = 1898285 ∧
      crystalSeparating.primeFactors.card = 15 ∧
      Odd crystalSeparating ∧
      crystalSeparating % 6 = 1 := by
  have s0 : 1 ≤ (1 : ℕ) ∧ divisorCount 1 = 1 ∧ divisorSum 1 = 1 ∧
      (1 : ℕ).primeFactors.card = 0 := ⟨le_rfl, divisorCount_one, divisorSum_one, by simp⟩
  have s1 := append_prime_pow s0.1 (p := 5) (e := 2) (sp := 31)
    (by norm_num) (by norm_num) (by norm_num) s0.2.1 s0.2.2.1 (by norm_num) s0.2.2.2
  have s2 := append_prime_pow s1.1 (p := 7) (e := 8) (sp := 6725601)
    (by norm_num) (by norm_num) (by norm_num) s1.2.1 s1.2.2.1 (by norm_num) s1.2.2.2
  have s3 := append_prime_pow s2.1 (p := 11) (e := 2) (sp := 133)
    (by norm_num) (by norm_num) (by norm_num) s2.2.1 s2.2.2.1 (by norm_num) s2.2.2.2
  have s4 := append_prime_pow s3.1 (p := 13) (e := 1) (sp := 14)
    (by norm_num) (by norm_num) (by norm_num) s3.2.1 s3.2.2.1 (by norm_num) s3.2.2.2
  have s5 := append_prime_pow s4.1 (p := 17) (e := 2) (sp := 307)
    (by norm_num) (by norm_num) (by norm_num) s4.2.1 s4.2.2.1 (by norm_num) s4.2.2.2
  have s6 := append_prime_pow s5.1 (p := 19) (e := 3) (sp := 7240)
    (by norm_num) (by norm_num) (by norm_num) s5.2.1 s5.2.2.1 (by norm_num) s5.2.2.2
  have s7 := append_prime_pow s6.1 (p := 31) (e := 2) (sp := 993)
    (by norm_num) (by norm_num) (by norm_num) s6.2.1 s6.2.2.1 (by norm_num) s6.2.2.2
  have s8 := append_prime_pow s7.1 (p := 37) (e := 2) (sp := 1407)
    (by norm_num) (by norm_num) (by norm_num) s7.2.1 s7.2.2.1 (by norm_num) s7.2.2.2
  have s9 := append_prime_pow s8.1 (p := 67) (e := 1) (sp := 68)
    (by norm_num) (by norm_num) (by norm_num) s8.2.1 s8.2.2.1 (by norm_num) s8.2.2.2
  have s10 := append_prime_pow s9.1 (p := 181) (e := 1) (sp := 182)
    (by norm_num) (by norm_num) (by norm_num) s9.2.1 s9.2.2.1 (by norm_num) s9.2.2.2
  have s11 := append_prime_pow s10.1 (p := 307) (e := 1) (sp := 308)
    (by norm_num) (by norm_num) (by norm_num) s10.2.1 s10.2.2.1 (by norm_num) s10.2.2.2
  have s12 := append_prime_pow s11.1 (p := 331) (e := 2) (sp := 109893)
    (by norm_num) (by norm_num) (by norm_num) s11.2.1 s11.2.2.1 (by norm_num) s11.2.2.2
  have s13 := append_prime_pow s12.1 (p := 1063) (e := 1) (sp := 1064)
    (by norm_num) (by norm_num) (by norm_num) s12.2.1 s12.2.2.1 (by norm_num) s12.2.2.2
  have s14 := append_prime_pow s13.1 (p := 2617) (e := 1) (sp := 2618)
    (by norm_num) (by norm_num) (by norm_num) s13.2.1 s13.2.2.1 (by norm_num) s13.2.2.2
  have s15 := append_prime_pow s14.1 (p := 5233) (e := 1) (sp := 5234)
    (by norm_num) (by norm_num) (by norm_num) s14.2.1 s14.2.2.1 (by norm_num) s14.2.2.2
  have hkeq : 1 * 5 ^ 2 * 7 ^ 8 * 11 ^ 2 * 13 ^ 1 * 17 ^ 2 * 19 ^ 3 * 31 ^ 2 * 37 ^ 2 *
      67 ^ 1 * 181 ^ 1 * 307 ^ 1 * 331 ^ 2 * 1063 ^ 1 * 2617 ^ 1 * 5233 ^ 1 =
        crystalSeparating := by
    unfold crystalSeparating
    norm_num
  have htc1 : divisorCount crystalSeparating = 3359232 := by
    rw [← hkeq, s15.2.1]
  set g1 : ℕ := 5 * 7 ^ 8 * 11 ^ 2 * 13 * 17 ^ 2 * 19 ^ 3 * 31 * 37 * 67 * 181 * 307 * 331 *
    1063 * 2617 * 5233
  have hg1 : 0 < g1 := by positivity
  have hsum1 : divisorSum crystalSeparating = 3981312 * g1 := by
    rw [← hkeq, s15.2.2.1]
    ring
  have hkfac : crystalSeparating = 1898285 * g1 := by
    unfold crystalSeparating
    ring
  have hcard : crystalSeparating.primeFactors.card = 15 := by
    rw [← hkeq, s15.2.2.2]
  have hmod6 : crystalSeparating % 6 = 1 := by
    unfold crystalSeparating
    norm_num
  have hodd : Odd crystalSeparating := by
    rw [Nat.odd_iff]
    omega
  have hab1 := abundancy_from_factor hg1 hsum1 hkfac (by norm_num)
  have hsum2 : divisorSum (2 * crystalSeparating) = 5971968 * (2 * g1) := by
    rw [divisorSum_two_mul_odd hodd, hsum1]
    ring
  have h2kfac : 2 * crystalSeparating = 1898285 * (2 * g1) := by
    rw [hkfac]
    ring
  have hab2 := abundancy_from_factor (show 0 < 2 * g1 by positivity) hsum2 h2kfac (by norm_num)
  have htc2 : divisorCount (2 * crystalSeparating) = 6718464 := by
    rw [divisorCount_two_mul_odd hodd, htc1]
  exact ⟨htc1, hab1.1, hab1.2, htc2, hab2.1, hab2.2, hcard, hodd, hmod6⟩

private lemma crystalHighExcess_stats :
    divisorCount crystalHighExcess = 5202247680 ∧
      abundancyNum crystalHighExcess = 679477248 ∧
      abundancyDen crystalHighExcess = 301975811 ∧
      divisorCount (2 * crystalHighExcess) = 10404495360 ∧
      abundancyNum (2 * crystalHighExcess) = 1019215872 ∧
      abundancyDen (2 * crystalHighExcess) = 301975811 ∧
      crystalHighExcess.primeFactors.card = 21 ∧
      Odd crystalHighExcess ∧
      crystalHighExcess % 6 = 5 := by
  have s0 : 1 ≤ (1 : ℕ) ∧ divisorCount 1 = 1 ∧ divisorSum 1 = 1 ∧
      (1 : ℕ).primeFactors.card = 0 := ⟨le_rfl, divisorCount_one, divisorSum_one, by simp⟩
  have s1 := append_prime_pow s0.1 (p := 5) (e := 6) (sp := 19531)
    (by norm_num) (by norm_num) (by norm_num) s0.2.1 s0.2.2.1 (by norm_num) s0.2.2.2
  have s2 := append_prime_pow s1.1 (p := 7) (e := 6) (sp := 137257)
    (by norm_num) (by norm_num) (by norm_num) s1.2.1 s1.2.2.1 (by norm_num) s1.2.2.2
  have s3 := append_prime_pow s2.1 (p := 11) (e := 2) (sp := 133)
    (by norm_num) (by norm_num) (by norm_num) s2.2.1 s2.2.2.1 (by norm_num) s2.2.2.2
  have s4 := append_prime_pow s3.1 (p := 13) (e := 3) (sp := 2380)
    (by norm_num) (by norm_num) (by norm_num) s3.2.1 s3.2.2.1 (by norm_num) s3.2.2.2
  have s5 := append_prime_pow s4.1 (p := 17) (e := 4) (sp := 88741)
    (by norm_num) (by norm_num) (by norm_num) s4.2.1 s4.2.2.1 (by norm_num) s4.2.2.2
  have s6 := append_prime_pow s5.1 (p := 19) (e := 3) (sp := 7240)
    (by norm_num) (by norm_num) (by norm_num) s5.2.1 s5.2.2.1 (by norm_num) s5.2.2.2
  have s7 := append_prime_pow s6.1 (p := 29) (e := 2) (sp := 871)
    (by norm_num) (by norm_num) (by norm_num) s6.2.1 s6.2.2.1 (by norm_num) s6.2.2.2
  have s8 := append_prime_pow s7.1 (p := 37) (e := 3) (sp := 52060)
    (by norm_num) (by norm_num) (by norm_num) s7.2.1 s7.2.2.1 (by norm_num) s7.2.2.2
  have s9 := append_prime_pow s8.1 (p := 43) (e := 3) (sp := 81400)
    (by norm_num) (by norm_num) (by norm_num) s8.2.1 s8.2.2.1 (by norm_num) s8.2.2.2
  have s10 := append_prime_pow s9.1 (p := 67) (e := 1) (sp := 68)
    (by norm_num) (by norm_num) (by norm_num) s9.2.1 s9.2.2.1 (by norm_num) s9.2.2.2
  have s11 := append_prime_pow s10.1 (p := 73) (e := 1) (sp := 74)
    (by norm_num) (by norm_num) (by norm_num) s10.2.1 s10.2.2.1 (by norm_num) s10.2.2.2
  have s12 := append_prime_pow s11.1 (p := 109) (e := 1) (sp := 110)
    (by norm_num) (by norm_num) (by norm_num) s11.2.1 s11.2.2.1 (by norm_num) s11.2.2.2
  have s13 := append_prime_pow s12.1 (p := 137) (e := 2) (sp := 18907)
    (by norm_num) (by norm_num) (by norm_num) s12.2.1 s12.2.2.1 (by norm_num) s12.2.2.2
  have s14 := append_prime_pow s13.1 (p := 181) (e := 1) (sp := 182)
    (by norm_num) (by norm_num) (by norm_num) s13.2.1 s13.2.2.1 (by norm_num) s13.2.2.2
  have s15 := append_prime_pow s14.1 (p := 257) (e := 1) (sp := 258)
    (by norm_num) (by norm_num) (by norm_num) s14.2.1 s14.2.2.1 (by norm_num) s14.2.2.2
  have s16 := append_prime_pow s15.1 (p := 263) (e := 2) (sp := 69433)
    (by norm_num) (by norm_num) (by norm_num) s15.2.1 s15.2.2.1 (by norm_num) s15.2.2.2
  have s17 := append_prime_pow s16.1 (p := 4733) (e := 1) (sp := 4734)
    (by norm_num) (by norm_num) (by norm_num) s16.2.1 s16.2.2.1 (by norm_num) s16.2.2.2
  have s18 := append_prime_pow s17.1 (p := 11093) (e := 1) (sp := 11094)
    (by norm_num) (by norm_num) (by norm_num) s17.2.1 s17.2.2.1 (by norm_num) s17.2.2.2
  have s19 := append_prime_pow s18.1 (p := 19531) (e := 1) (sp := 19532)
    (by norm_num) (by norm_num) (by norm_num) s18.2.1 s18.2.2.1 (by norm_num) s18.2.2.2
  have s20 := append_prime_pow s19.1 (p := 44371) (e := 1) (sp := 44372)
    (by norm_num) (by norm_num) (by norm_num) s19.2.1 s19.2.2.1 (by norm_num) s19.2.2.2
  have s21 := append_prime_pow s20.1 (p := 88741) (e := 1) (sp := 88742)
    (by norm_num) (by norm_num) (by norm_num) s20.2.1 s20.2.2.1 (by norm_num) s20.2.2.2
  have hkeq : 1 * 5 ^ 6 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 ^ 4 * 19 ^ 3 * 29 ^ 2 * 37 ^ 3 *
      43 ^ 3 * 67 ^ 1 * 73 ^ 1 * 109 ^ 1 * 137 ^ 2 * 181 ^ 1 * 257 ^ 1 * 263 ^ 2 * 4733 ^ 1 *
      11093 ^ 1 * 19531 ^ 1 * 44371 ^ 1 * 88741 ^ 1 = crystalHighExcess := by
    unfold crystalHighExcess
    norm_num
  have htc1 : divisorCount crystalHighExcess = 5202247680 := by
    rw [← hkeq, s21.2.1]
  set g2 : ℕ := 5 ^ 6 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 ^ 2 * 19 ^ 3 * 29 * 37 ^ 3 * 43 ^ 3 *
    67 * 73 * 109 * 137 * 181 * 257 * 263 * 4733 * 11093 * 19531 * 44371 * 88741
  have hg2 : 0 < g2 := by positivity
  have hsum1 : divisorSum crystalHighExcess = 679477248 * g2 := by
    rw [← hkeq, s21.2.2.1]
    ring
  have hkfac : crystalHighExcess = 301975811 * g2 := by
    unfold crystalHighExcess
    ring
  have hcard : crystalHighExcess.primeFactors.card = 21 := by
    rw [← hkeq, s21.2.2.2]
  have hmod6 : crystalHighExcess % 6 = 5 := by
    unfold crystalHighExcess
    norm_num
  have hodd : Odd crystalHighExcess := by
    rw [Nat.odd_iff]
    omega
  have hab1 := abundancy_from_factor hg2 hsum1 hkfac (by norm_num)
  have hsum2 : divisorSum (2 * crystalHighExcess) = 1019215872 * (2 * g2) := by
    rw [divisorSum_two_mul_odd hodd, hsum1]
    ring
  have h2kfac : 2 * crystalHighExcess = 301975811 * (2 * g2) := by
    rw [hkfac]
    ring
  have hab2 := abundancy_from_factor (show 0 < 2 * g2 by positivity) hsum2 h2kfac (by norm_num)
  have htc2 : divisorCount (2 * crystalHighExcess) = 10404495360 := by
    rw [divisorCount_two_mul_odd hodd, htc1]
  exact ⟨htc1, hab1.1, hab1.2, htc2, hab2.1, hab2.2, hcard, hodd, hmod6⟩

/-- Complete exact invariants of the three `{2, 3}`-closed non-multiple-of-`3` counterexample
crystals `crystalMinimal` (`ω = 12`, `1 mod 6`, ratio `7 / 2`, also in `IsAbundancyDom`),
`crystalSeparating` (`ω = 15`, `1 mod 6`, avoiding `{29, 109, 263, 4733}`, ratio `9 / 8`, failing
`IsAbundancyDom`), and `crystalHighExcess` (`ω = 21`, `5 mod 6`, ratio `245 / 24 > 10`), together
with all five `13`-prime spare-denominator extensions `crystalMinimal * q` for
`q ∈ {41, 173, 811, 1051, 1217}`. -/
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
  have hm := crystalMinimal_stats
  have hs := crystalSeparating_stats
  have hh := crystalHighExcess_stats
  have hm3 : ¬ 3 ∣ crystalMinimal := by omega
  have hs3 : ¬ 3 ∣ crystalSeparating := by omega
  have hh3 : ¬ 3 ∣ crystalHighExcess := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by unfold crystalMinimal; norm_num, ⟨hm.2.2.2.2.2.2.2.1, by omega⟩, hm3,
      hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
      ⟨odd_pos hm.2.2.2.2.2.2.2.1, by omega⟩, hm.1, hm.2.1⟩
  · refine ⟨by unfold crystalSeparating; norm_num, ⟨hs.2.2.2.2.2.2.2.1, by omega⟩, hs3,
      hs.2.2.2.2.2.2.2.2, hs.2.2.2.2.2.2.1, ?_, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
      fun h => by have := h.2; omega, hs.1, hs.2.1⟩
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    unfold crystalSeparating
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  · refine ⟨⟨hh.2.2.2.2.2.2.2.1, by omega⟩, hh3, hh.2.2.2.2.2.2.2.2, hh.2.2.2.2.2.2.1,
      hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1, by omega,
      ⟨odd_pos hh.2.2.2.2.2.2.2.1, by omega⟩⟩
  · intro q hq
    have hext := two_three_closed_crystal_and_extensions.2.2
    have hhelper : ∀ q d m : ℕ, q.Prime → 5 ≤ q → ¬ q ∣ crystalMinimal →
        d ∣ 53389 → 2 ∣ m → 2 ≤ m → Nat.Coprime m (53389 / d) → q + 1 = m * d →
        m * 165888 ≤ 2 * 580608 →
        IsA388277 (crystalMinimal * q) ∧ ¬ 3 ∣ crystalMinimal * q ∧
          (crystalMinimal * q).primeFactors.card = 13 := by
      intro q' d m hqp hq5 hqnk hd hm2 hmge hcop hq1 hcond
      have hres := hext crystalMinimal q' d m hm.2.2.2.2.2.2.2.1 hm3
        hm.2.2.2.2.2.2.2.2.2.1 hqp hq5 hqnk (hm.2.2.2.2.2.2.2.2.2.2 q' hqp hq5 hqnk)
        (hm.2.2.1 ▸ hd) hm2 hmge (hm.2.2.1 ▸ hcop) hq1
      have hmem : IsA388277 (crystalMinimal * q') :=
        hres.2.2 (by rw [hm.2.2.2.1, hm.2.2.2.2.1]; exact hcond)
      have hn3 : ¬ 3 ∣ crystalMinimal * q' := fun hd3 => by
        have h3p : Nat.Prime 3 := by norm_num
        rcases h3p.dvd_mul.mp hd3 with h1 | h2
        · exact hm3 h1
        · have := (Nat.prime_dvd_prime_iff_eq h3p hqp).mp h2; omega
      have hcop_kq : Nat.Coprime crystalMinimal q' :=
        (hqp.coprime_iff_not_dvd.mpr hqnk).symm
      have hcard : (crystalMinimal * q').primeFactors.card = 13 := by
        rw [hcop_kq.primeFactors_mul, hqp.primeFactors, Finset.union_comm,
          Finset.singleton_union,
          Finset.card_insert_of_notMem (fun h => hqnk (Nat.dvd_of_mem_primeFactors h)),
          hm.2.2.2.2.2.2.1]
      exact ⟨hmem, hn3, hcard⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact hhelper 41 7 6 (by norm_num) (by norm_num) (by unfold crystalMinimal; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hhelper 173 29 6 (by norm_num) (by norm_num) (by unfold crystalMinimal; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hhelper 811 203 4 (by norm_num) (by norm_num) (by unfold crystalMinimal; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hhelper 1051 263 4 (by norm_num) (by norm_num) (by unfold crystalMinimal; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hhelper 1217 203 6 (by norm_num) (by norm_num) (by unfold crystalMinimal; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Disproof of Antti Karttunen's conjecture on OEIS A388277 (November 30, 2026): not all terms
of OEIS A388277 are multiples of `3`. -/
theorem not_all_a388277_dvd_three : ¬ (∀ k : ℕ, IsA388277 k → 3 ∣ k) := by
  intro hall
  have hc := crystal_counterexamples_complete.1
  exact hc.2.2.1 (hall crystalMinimal hc.2.1)

/-! ### Section 4: Squarefree, prime-power, and biprime Diophantine classifications -/

private lemma isA388277_three : IsA388277 3 := by
  have hodd : Odd 3 := ⟨1, rfl⟩
  have h3p : Nat.Prime 3 := by norm_num
  have htc : divisorCount (2 * 3) = 4 := by
    rw [divisorCount_two_mul_odd hodd, divisorCount_prime h3p]
  have hts : divisorSum (2 * 3) = 12 := by
    rw [divisorSum_two_mul_odd hodd, divisorSum_prime h3p]
  refine ⟨hodd, ?_⟩
  rw [abundancyNum, htc, hts]
  norm_num

private lemma not_isA388277_one : ¬ IsA388277 1 := by
  rintro ⟨_, h⟩
  rw [show 2 * 1 = 2 from rfl, abundancyNum, divisorSum_two, divisorCount_two] at h
  norm_num at h

private lemma squarefree_odd_prod_ge_five {m : ℕ} (hm : Squarefree m) (hm_odd : Odd m)
    (hm3 : ¬ 3 ∣ m) :
    (∀ p ∈ m.primeFactors, 5 ≤ p) ∧
      m = ∏ p ∈ m.primeFactors, p ∧
      divisorCount m = 2 ^ m.primeFactors.card ∧
      divisorSum m = ∏ p ∈ m.primeFactors, (p + 1) := by
  have hm0 : m ≠ 0 := (Nat.ne_of_gt (odd_pos hm_odd))
  have hfac1 : ∀ p ∈ m.primeFactors, m.factorization p = 1 := by
    intro p hp
    have hpos : 0 < m.factorization p := Nat.Prime.factorization_pos_of_dvd
      (Nat.prime_of_mem_primeFactors hp) hm0 (Nat.dvd_of_mem_primeFactors hp)
    have hle1 : m.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : p ^ 2 ∣ m :=
        dvd_trans (Nat.pow_dvd_pow p (show 2 ≤ m.factorization p by omega))
          (Nat.ordProj_dvd m p)
      have hunit : IsUnit p := hm p (by simpa [sq] using h2)
      exact (Nat.prime_of_mem_primeFactors hp).not_isUnit hunit
    omega
  have hge5 : ∀ p ∈ m.primeFactors, 5 ≤ p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun h => by subst h; rcases hm_odd with ⟨r, rfl⟩; omega
    have hp3 : p ≠ 3 := fun h => by subst h; exact hm3 hd
    have hp4 : p ≠ 4 := fun h => by subst h; exact (by norm_num : ¬ Nat.Prime 4) hpp
    have := hpp.two_le
    omega
  have hm_eq : m = ∏ p ∈ m.primeFactors, p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0, Finsupp.prod,
      Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hfac1 p hp, pow_one]
  have htc : divisorCount m = 2 ^ m.primeFactors.card := by
    rw [divisorCount_prod_primeFactors hm0]
    calc ∏ p ∈ m.primeFactors, (m.factorization p + 1)
        = ∏ _p ∈ m.primeFactors, 2 := Finset.prod_congr rfl fun p hp => by rw [hfac1 p hp]
      _ = 2 ^ m.primeFactors.card := by simp
  have hts : divisorSum m = ∏ p ∈ m.primeFactors, (p + 1) := by
    rw [divisorSum_prod_primeFactors hm0]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hfac1 p hp, pow_one, divisorSum_prime (Nat.prime_of_mem_primeFactors hp)]
  exact ⟨hge5, hm_eq, htc, hts⟩

private lemma squarefree_no_prime_ge_five {m : ℕ} (hm : Squarefree m) (hm_odd : Odd m)
    (hm3 : ¬ 3 ∣ m) (hm2 : 2 ≤ m)
    (hineq : (∏ p ∈ m.primeFactors, (p + 1)) ≤
      2 ^ m.primeFactors.card * Nat.gcd m (∏ p ∈ m.primeFactors, (p + 1))) :
    False := by
  have hst := squarefree_odd_prod_ge_five hm hm_odd hm3
  set S := m.primeFactors
  have hnonempty : S.Nonempty := Nat.nonempty_primeFactors.mpr hm2
  have htwo_dvd : ∀ p ∈ S, 2 ∣ p + 1 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp5 := hst.1 p hp
    have hodd := hpp.odd_of_ne_two (by omega)
    rcases hodd with ⟨r, rfl⟩
    exact ⟨r + 1, by ring⟩
  have hprod_eq : (∏ p ∈ S, (p + 1)) = 2 ^ S.card * ∏ p ∈ S, ((p + 1) / 2) := by
    calc (∏ p ∈ S, (p + 1)) = ∏ p ∈ S, (2 * ((p + 1) / 2)) :=
          Finset.prod_congr rfl fun p hp => (Nat.mul_div_cancel' (htwo_dvd p hp)).symm
      _ = 2 ^ S.card * ∏ p ∈ S, ((p + 1) / 2) := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hcop_m2 : Nat.Coprime m (2 ^ S.card) := by
    refine Nat.Coprime.pow_right S.card ?_
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    rcases hm_odd with ⟨r, rfl⟩
    omega
  set U := ∏ p ∈ S, ((p + 1) / 2)
  have hgcd_eq : Nat.gcd m (∏ p ∈ S, (p + 1)) = Nat.gcd m U := by
    rw [hprod_eq, coprime_gcd_mul_right hcop_m2]
  rw [hgcd_eq, hprod_eq] at hineq
  have h2pos : 0 < 2 ^ S.card := by positivity
  have hU_le : U ≤ Nat.gcd m U := Nat.le_of_mul_le_mul_left hineq h2pos
  have hU_pos : 0 < U := Finset.prod_pos fun p hp => by
    have := hst.1 p hp; omega
  have hU_eq : Nat.gcd m U = U := le_antisymm (Nat.le_of_dvd hU_pos (Nat.gcd_dvd_right m U)) hU_le
  have hU_dvd : U ∣ m := hU_eq ▸ Nat.gcd_dvd_left m U
  set p₀ := S.min' hnonempty
  have hp₀S : p₀ ∈ S := Finset.min'_mem S hnonempty
  have hp₀5 : 5 ≤ p₀ := hst.1 p₀ hp₀S
  have hu₀_ge : 3 ≤ (p₀ + 1) / 2 := by omega
  have hu₀_dvd : (p₀ + 1) / 2 ∣ m :=
    dvd_trans (Finset.dvd_prod_of_mem (fun p => (p + 1) / 2) hp₀S) hU_dvd
  obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (show (p₀ + 1) / 2 ≠ 1 by omega)
  have hqm : q ∣ m := dvd_trans hqd hu₀_dvd
  have hqS : q ∈ S := Nat.mem_primeFactors.mpr ⟨hqp, hqm, (Nat.ne_of_gt (odd_pos hm_odd))⟩
  have hp₀_le_q : p₀ ≤ q := Finset.min'_le S q hqS
  have hq_le : q ≤ (p₀ + 1) / 2 := Nat.le_of_dvd (by omega) hqd
  omega

private lemma pow_three_gt (e : ℕ) (he : 2 ≤ e) : 8 * (e + 1) < 3 ^ (e + 1) - 1 := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
    omega

private lemma pow_five_gt (e : ℕ) (he : 1 ≤ e) : 16 * (e + 1) < 3 * (5 ^ (e + 1) - 1) := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 5 ^ (k + 2) = 5 * 5 ^ (k + 1) := pow_succ' 5 (k + 1)
    omega

/-- Complete classifications of all squarefree terms and all prime-power (at most one distinct
prime factor) terms of OEIS A388277: in both families, `k = 3` is the unique member. -/
theorem a388277_squarefree_and_prime_pow_iff :
    (∀ k : ℕ, (IsA388277 k ∧ Squarefree k) ↔ k = 3) ∧
    (∀ k : ℕ, (IsA388277 k ∧ k.primeFactors.card ≤ 1) ↔ k = 3) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · constructor
    · rintro ⟨hk, hsq⟩
      have hmul := isA388277_iff_mul.mp hk
      have hodd := hmul.1
      have hineq := hmul.2
      rw [divisorSum_two_mul_odd hodd, divisorCount_two_mul_odd hodd] at hineq
      have hk1 : 1 ≤ k := odd_pos hodd
      by_cases h3 : 3 ∣ k
      · rcases h3 with ⟨m, rfl⟩
        have hm3 : ¬ 3 ∣ m := fun h3m => by
          have h9 : 3 * 3 ∣ 3 * m := Nat.mul_dvd_mul_left 3 h3m
          exact (by norm_num : ¬ IsUnit (3 : ℕ)) (hsq 3 h9)
        have hm_sq : Squarefree m := hsq.squarefree_of_dvd (dvd_mul_left m 3)
        have hm_odd : Odd m := by
          rcases hodd with ⟨r, hr⟩
          rw [Nat.odd_iff]
          omega
        have hm1 : 1 ≤ m := odd_pos hm_odd
        rcases eq_or_lt_of_le hm1 with rfl | hm2
        · ring
        · have h3p : Nat.Prime 3 := by norm_num
          have hcop3m : Nat.Coprime 3 m := h3p.coprime_iff_not_dvd.mpr hm3
          have hst := squarefree_odd_prod_ge_five hm_sq hm_odd hm3
          rw [divisorSum_mul_of_coprime hcop3m, divisorSum_prime h3p,
            divisorCount_mul_of_coprime hcop3m, divisorCount_prime h3p,
            hst.2.2.1, hst.2.2.2] at hineq
          set P := ∏ p ∈ m.primeFactors, (p + 1)
          have hgcd_le : Nat.gcd (2 * (3 * m)) (3 * (4 * P)) ≤ 6 * Nat.gcd m P := by
            have h6m : 2 * (3 * m) = 6 * m := by ring
            have h12P : 3 * (4 * P) = 6 * (2 * P) := by ring
            have hcop_m2 : Nat.Coprime m 2 := by
              rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
              rcases hm_odd with ⟨r, rfl⟩
              omega
            rw [h6m, h12P, Nat.gcd_mul_left, coprime_gcd_mul_right hcop_m2]
          have hstep : 12 * P ≤ 4 * 2 ^ m.primeFactors.card * (6 * Nat.gcd m P) := by
            calc 12 * P = 3 * (4 * P) := by ring
              _ ≤ 2 * (2 * 2 ^ m.primeFactors.card) *
                    Nat.gcd (2 * (3 * m)) (3 * (4 * P)) := hineq
              _ ≤ 2 * (2 * 2 ^ m.primeFactors.card) * (6 * Nat.gcd m P) :=
                  Nat.mul_le_mul_left _ hgcd_le
              _ = 4 * 2 ^ m.primeFactors.card * (6 * Nat.gcd m P) := by ring
          have hgcd_exact : Nat.gcd (2 * (3 * m)) (3 * (4 * P)) = 6 * Nat.gcd m P := by
            have h6m : 2 * (3 * m) = 6 * m := by ring
            have h12P : 3 * (4 * P) = 6 * (2 * P) := by ring
            have hcop_m2 : Nat.Coprime m 2 := by
              rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
              rcases hm_odd with ⟨r, rfl⟩
              omega
            rw [h6m, h12P, Nat.gcd_mul_left, coprime_gcd_mul_right hcop_m2]
          rw [hgcd_exact] at hineq
          have hP2 : P ≤ 2 * 2 ^ m.primeFactors.card * Nat.gcd m P := by
            have : 12 * P ≤ 12 * (2 * 2 ^ m.primeFactors.card * Nat.gcd m P) := by linarith
            exact Nat.le_of_mul_le_mul_left this (by norm_num)
          have hP_strict : P ≤ 2 ^ m.primeFactors.card * Nat.gcd m P := by
            have h4dvd : ∀ p ∈ m.primeFactors, 2 ∣ p + 1 := fun p hp => by
              have hpp := Nat.prime_of_mem_primeFactors hp
              have hp5 := hst.1 p hp
              rcases hpp.odd_of_ne_two (by omega) with ⟨r, rfl⟩
              exact ⟨r + 1, by ring⟩
            have hfact : P = 2 ^ m.primeFactors.card * ∏ p ∈ m.primeFactors, ((p + 1) / 2) := by
              calc P = ∏ p ∈ m.primeFactors, (2 * ((p + 1) / 2)) :=
                    Finset.prod_congr rfl fun p hp => (Nat.mul_div_cancel' (h4dvd p hp)).symm
                _ = 2 ^ m.primeFactors.card * ∏ p ∈ m.primeFactors, ((p + 1) / 2) := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const]
            set U := ∏ p ∈ m.primeFactors, ((p + 1) / 2)
            have hcop_m2k : Nat.Coprime m (2 ^ m.primeFactors.card) := by
              refine Nat.Coprime.pow_right _ ?_
              rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
              rcases hm_odd with ⟨r, rfl⟩
              omega
            have hgm : Nat.gcd m P = Nat.gcd m U := by
              rw [hfact, coprime_gcd_mul_right hcop_m2k]
            have hU_le2 : U ≤ 2 * Nat.gcd m U := by
              rw [hgm, hfact] at hP2
              have h2pos : 0 < 2 ^ m.primeFactors.card := by positivity
              have : 2 ^ m.primeFactors.card * U ≤
                  2 ^ m.primeFactors.card * (2 * Nat.gcd m U) := by linarith
              exact Nat.le_of_mul_le_mul_left this h2pos
            have hU_pos : 0 < U := Finset.prod_pos fun p hp => by
              have := hst.1 p hp; omega
            rcases Nat.gcd_dvd_right m U with ⟨c, hc⟩
            have hc12 : c = 1 ∨ c = 2 := by
              have hpos : 0 < Nat.gcd m U := Nat.gcd_pos_of_pos_left _ (by omega)
              have hcpos : 0 < c := by
                rcases Nat.eq_zero_or_pos c with rfl | hcp
                · simp at hc; omega
                · exact hcp
              have hcle : c ≤ 2 := by nlinarith
              omega
            rcases hc12 with rfl | rfl
            · rw [hgm, hfact]
              have : U = Nat.gcd m U := by omega
              rw [← this]
            · exfalso
              have _ : 2 ∣ U := ⟨Nat.gcd m U, by linarith⟩
              have hg_odd : ¬ 2 ∣ Nat.gcd m U := fun h2g => by
                have h2m : 2 ∣ m := dvd_trans h2g (Nat.gcd_dvd_left m U)
                rcases hm_odd with ⟨r, rfl⟩
                omega
              have hU_div2_dvd : U / 2 ∣ m := by
                have hdiv : U / 2 = Nat.gcd m U := by
                  have h2pos : 0 < 2 := by norm_num
                  calc U / 2 = Nat.gcd m U * 2 / 2 := congrArg (· / 2) (by linarith)
                    _ = Nat.gcd m U := Nat.mul_div_cancel _ h2pos
                rw [hdiv]
                exact Nat.gcd_dvd_left m U
              set p₀ := m.primeFactors.min' (Nat.nonempty_primeFactors.mpr hm2)
              have hp₀S : p₀ ∈ m.primeFactors := Finset.min'_mem _ _
              have hp₀5 : 5 ≤ p₀ := hst.1 p₀ hp₀S
              have hu₀_dvd_U : (p₀ + 1) / 2 ∣ U :=
                Finset.dvd_prod_of_mem (fun p => (p + 1) / 2) hp₀S
              have hv_ge : 3 ≤ if 2 ∣ (p₀ + 1) / 2 then (p₀ + 1) / 4 else (p₀ + 1) / 2 := by
                split_ifs with h2d
                · have hp₀_ne7 : p₀ ≠ 7 := fun hp7 => by
                    have h4U : 4 ∣ U := by
                      have hu7 : (p₀ + 1) / 2 = 4 := by omega
                      exact hu7 ▸ hu₀_dvd_U
                    rcases h4U with ⟨t, ht⟩
                    exact hg_odd ⟨t, by omega⟩
                  have hp₀11 : 11 ≤ p₀ := by
                    have hp₀p := Nat.prime_of_mem_primeFactors hp₀S
                    by_contra hlt
                    have hcases : p₀ = 5 ∨ p₀ = 6 ∨ p₀ = 8 ∨ p₀ = 9 ∨ p₀ = 10 := by omega
                    rcases hcases with h | h | h | h | h
                    · rw [h] at h2d; norm_num at h2d
                    · rw [h] at hp₀p; norm_num at hp₀p
                    · rw [h] at hp₀p; norm_num at hp₀p
                    · rw [h] at hp₀p; norm_num at hp₀p
                    · rw [h] at hp₀p; norm_num at hp₀p
                  omega
                · omega
              set w := if 2 ∣ (p₀ + 1) / 2 then (p₀ + 1) / 4 else (p₀ + 1) / 2
              have hw_dvd : w ∣ Nat.gcd m U := by
                dsimp [w]
                split_ifs with h2d
                · rcases h2d with ⟨t, ht⟩
                  have hteq : (p₀ + 1) / 4 = t := by omega
                  rw [hteq]
                  have : 2 * t ∣ 2 * Nat.gcd m U := by
                    rw [← ht, mul_comm 2 (Nat.gcd m U), ← hc]; exact hu₀_dvd_U
                  exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp this
                · have hcop2 : Nat.Coprime ((p₀ + 1) / 2) 2 := by
                    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
                    exact h2d
                  have : (p₀ + 1) / 2 ∣ Nat.gcd m U * 2 := hc ▸ hu₀_dvd_U
                  exact hcop2.dvd_of_dvd_mul_right this
              have hw_m : w ∣ m := dvd_trans hw_dvd (Nat.gcd_dvd_left m U)
              obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd (show w ≠ 1 by omega)
              have hrS : r ∈ m.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrd hw_m, (Nat.ne_of_gt (odd_pos hm_odd))⟩
              have hp₀_le_r : p₀ ≤ r := Finset.min'_le _ r hrS
              have hr_le_w : r ≤ w := Nat.le_of_dvd (by omega) hrd
              have hw_lt : w < p₀ := by
                dsimp [w]
                split_ifs <;> omega
              omega
          exact (squarefree_no_prime_ge_five hm_sq hm_odd hm3 hm2 hP_strict).elim
      · rcases eq_or_lt_of_le hk1 with rfl | hk2
        · exact (not_isA388277_one hk).elim
        · have hst := squarefree_odd_prod_ge_five hsq hodd h3
          rw [hst.2.2.1, hst.2.2.2] at hineq
          set P := ∏ p ∈ k.primeFactors, (p + 1)
          have hcop2k3 : Nat.Coprime (2 * k) 3 := by
            have h3p : Nat.Prime 3 := by norm_num
            refine (h3p.coprime_iff_not_dvd.mpr fun hd => ?_).symm
            rcases h3p.dvd_mul.mp hd with h1 | h2
            · omega
            · exact h3 h2
          have hgcd_le : Nat.gcd (2 * k) (3 * P) ≤ 2 * Nat.gcd k P := by
            rw [coprime_gcd_mul_right hcop2k3]
            exact Nat.le_of_dvd (Nat.mul_pos (by norm_num)
              (Nat.gcd_pos_of_pos_left _ (by omega)))
              (by
                have h1 : Nat.gcd (2 * k) P ∣ 2 * Nat.gcd k P := by
                  have hcop_k2 : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr (by
                    rcases hodd with ⟨r, hr⟩; omega)
                  have hd1 : Nat.gcd (2 * k) P ∣ Nat.gcd 2 P * Nat.gcd k P :=
                    coprime_gcd_mul_dvd hcop_k2
                  exact dvd_trans hd1 (Nat.mul_dvd_mul_right (Nat.gcd_dvd_left 2 P) _)
                exact h1)
          have hP_le : P ≤ 2 ^ k.primeFactors.card * Nat.gcd k P := by
            have h1 : 3 * P ≤ 4 * (2 ^ k.primeFactors.card * Nat.gcd k P) := by
              calc 3 * P ≤ 2 * 2 ^ k.primeFactors.card * Nat.gcd (2 * k) (3 * P) := hineq
                _ ≤ 2 * 2 ^ k.primeFactors.card * (2 * Nat.gcd k P) :=
                    Nat.mul_le_mul_left _ hgcd_le
                _ = 4 * (2 ^ k.primeFactors.card * Nat.gcd k P) := by ring
            have h2dvd : ∀ p ∈ k.primeFactors, 2 ∣ p + 1 := fun p hp => by
              have hpp := Nat.prime_of_mem_primeFactors hp
              have hp5 := hst.1 p hp
              rcases hpp.odd_of_ne_two (by omega) with ⟨r, rfl⟩
              exact ⟨r + 1, by ring⟩
            have hfact : P = 2 ^ k.primeFactors.card * ∏ p ∈ k.primeFactors, ((p + 1) / 2) := by
              calc P = ∏ p ∈ k.primeFactors, (2 * ((p + 1) / 2)) :=
                    Finset.prod_congr rfl fun p hp => (Nat.mul_div_cancel' (h2dvd p hp)).symm
                _ = 2 ^ k.primeFactors.card * ∏ p ∈ k.primeFactors, ((p + 1) / 2) := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const]
            set U := ∏ p ∈ k.primeFactors, ((p + 1) / 2)
            have hcop_k2m : Nat.Coprime k (2 ^ k.primeFactors.card) := by
              refine Nat.Coprime.pow_right _ ?_
              rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
              rcases hodd with ⟨r, rfl⟩
              omega
            have hgk : Nat.gcd k P = Nat.gcd k U := by
              rw [hfact, coprime_gcd_mul_right hcop_k2m]
            rw [hgk, hfact] at h1 ⊢
            have h2pos : 0 < 2 ^ k.primeFactors.card := by positivity
            have h3U : 3 * U ≤ 4 * Nat.gcd k U := by
              have : 2 ^ k.primeFactors.card * (3 * U) ≤
                  2 ^ k.primeFactors.card * (4 * Nat.gcd k U) := by linarith
              exact Nat.le_of_mul_le_mul_left this h2pos
            have hUpos : 0 < U := Finset.prod_pos fun p hp => by have := hst.1 p hp; omega
            rcases Nat.gcd_dvd_right k U with ⟨c, hc⟩
            have hc1 : c = 1 := by
              have hgpos : 0 < Nat.gcd k U := Nat.gcd_pos_of_pos_left _ (by omega)
              have hcpos : 0 < c := by
                rcases Nat.eq_zero_or_pos c with rfl | hcp
                · simp at hc; omega
                · exact hcp
              nlinarith
            subst hc1
            rw [mul_one] at hc
            exact Nat.mul_le_mul_left _ (le_of_eq hc)
          exact (squarefree_no_prime_ge_five hsq hodd h3 hk2 hP_le).elim
    · rintro rfl
      exact ⟨isA388277_three, (show Nat.Prime 3 by norm_num).squarefree⟩
  · constructor
    · rintro ⟨hk, hcard⟩
      have hmul := isA388277_iff_mul.mp hk
      have hodd := hmul.1
      have hineq := hmul.2
      have hk1 : 1 ≤ k := odd_pos hodd
      have h01 : k.primeFactors.card = 0 ∨ k.primeFactors.card = 1 := by omega
      rcases h01 with h0 | h1
      · have hkeq1 : k = 1 := by
          rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h0
          rcases h0 with rfl | rfl
          · omega
          · rfl
        subst hkeq1
        exact (not_isA388277_one hk).elim
      · rcases Finset.card_eq_one.mp h1 with ⟨p, hpf⟩
        have hpmem : p ∈ k.primeFactors := hpf ▸ Finset.mem_singleton_self p
        have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
        set e := k.factorization p
        have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega)
          (Nat.dvd_of_mem_primeFactors hpmem)
        have hkeq : k = p ^ e := by
          conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (show k ≠ 0 by omega),
            Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton]
        have hp_odd : p ≠ 2 := fun h2 => by
          subst h2
          have : 2 ∣ k := Nat.dvd_of_mem_primeFactors hpmem
          rcases hodd with ⟨r, rfl⟩
          omega
        rw [divisorSum_two_mul_odd hodd, divisorCount_two_mul_odd hodd, hkeq,
          divisorCount_prime_pow hp] at hineq
        have hcop_ps : Nat.Coprime (p ^ e) (divisorSum (p ^ e)) :=
          (coprime_prime_divisorSum_prime_pow hp).pow_left e
        by_cases hp3 : p = 3
        · subst hp3
          rcases eq_or_lt_of_le he1 with he_eq | he2
          · rw [hkeq, ← he_eq, pow_one]
          · exfalso
            have hgcd_le : Nat.gcd (2 * 3 ^ e) (3 * divisorSum (3 ^ e)) ≤ 6 := by
              have h6 : Nat.gcd (2 * 3 ^ e) (3 * divisorSum (3 ^ e)) ∣ 6 := by
                have hcop23 : Nat.Coprime 2 (3 ^ e) := by
                  refine Nat.Coprime.pow_right e (by norm_num)
                have h2d : Nat.gcd 2 (3 * divisorSum (3 ^ e)) ∣ 2 := Nat.gcd_dvd_left _ _
                have h3d : Nat.gcd (3 ^ e) (3 * divisorSum (3 ^ e)) = 3 := by
                  have h3pow : 3 ^ e = 3 * 3 ^ (e - 1) := by
                    rw [← pow_succ']; congr 1; omega
                  have hc : Nat.Coprime (3 ^ (e - 1)) (divisorSum (3 ^ e)) :=
                    (coprime_prime_divisorSum_prime_pow (by norm_num)).pow_left (e - 1)
                  calc Nat.gcd (3 ^ e) (3 * divisorSum (3 ^ e))
                      = Nat.gcd (3 * 3 ^ (e - 1)) (3 * divisorSum (3 ^ e)) := by rw [← h3pow]
                    _ = 3 * Nat.gcd (3 ^ (e - 1)) (divisorSum (3 ^ e)) := Nat.gcd_mul_left _ _ _
                    _ = 3 := by rw [hc.gcd_eq_one, mul_one]
                have hd : Nat.gcd (2 * 3 ^ e) (3 * divisorSum (3 ^ e)) ∣
                    Nat.gcd 2 (3 * divisorSum (3 ^ e)) *
                      Nat.gcd (3 ^ e) (3 * divisorSum (3 ^ e)) :=
                  coprime_gcd_mul_dvd hcop23
                rw [h3d] at hd
                exact dvd_trans hd (Nat.mul_dvd_mul_right h2d 3)
              exact Nat.le_of_dvd (by norm_num) h6
            have hs_le : divisorSum (3 ^ e) ≤ 4 * (e + 1) := by
              have : 3 * divisorSum (3 ^ e) ≤ 2 * (e + 1) * 6 :=
                le_trans hineq (Nat.mul_le_mul_left _ hgcd_le)
              omega
            have hgeom := divisorSum_prime_pow_geom (e := e) (show Nat.Prime 3 by norm_num)
            have hgt := pow_three_gt e he2
            omega
        · exfalso
          have hp5 : 5 ≤ p := by
            have := hp.two_le
            have hp4 : p ≠ 4 := fun h => by subst h; exact (by norm_num : ¬ Nat.Prime 4) hp
            omega
          have hgcd_le : Nat.gcd (2 * p ^ e) (3 * divisorSum (p ^ e)) ≤ 2 := by
            have hcop3 : Nat.Coprime (2 * p ^ e) 3 := by
              have h3p : Nat.Prime 3 := by norm_num
              refine (h3p.coprime_iff_not_dvd.mpr fun hd => ?_).symm
              rcases h3p.dvd_mul.mp hd with h1 | h2
              · omega
              · have := (Nat.prime_dvd_prime_iff_eq h3p hp).mp (h3p.dvd_of_dvd_pow h2); omega
            rw [coprime_gcd_mul_right hcop3, mul_comm 2 (p ^ e),
              coprime_gcd_mul_left hcop_ps]
            exact Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 2 _)
          have hs_le : 3 * divisorSum (p ^ e) ≤ 4 * (e + 1) :=
            le_trans hineq (by
              have := Nat.mul_le_mul_left (2 * (e + 1)) hgcd_le
              linarith)
          have hmono : ∑ j ∈ Finset.range (e + 1), 5 ^ j ≤ divisorSum (p ^ e) := by
            rw [divisorSum_prime_pow hp]
            exact Finset.sum_le_sum fun j _ => Nat.pow_le_pow_left hp5 j
          have hg5 := geom_sum_nat 5 e
          have hgt := pow_five_gt e he1
          omega
    · rintro rfl
      refine ⟨isA388277_three, ?_⟩
      rw [(show Nat.Prime 3 by norm_num).primeFactors]
      simp

/-! ### Section 5: Universal Lifting-the-Exponent bound and biprime classifications -/

private lemma lte_odd_prime_step {q x : ℕ} (hq : q.Prime) (hqo : q ≠ 2)
    (hx : 1 < x) (hdvd : q ∣ x - 1) :
    (x ^ q - 1).factorization q = (x - 1).factorization q + 1 := by
  set k := (x - 1).factorization q
  have hx1_ne : x - 1 ≠ 0 := by omega
  have hqk : q ^ k ∣ x - 1 := Nat.ordProj_dvd (x - 1) q
  have hk1 : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hq hx1_ne hdvd
  have hgeom : x ^ q - 1 = (x - 1) * ∑ j ∈ Finset.range q, x ^ j := by
    rcases q with _ | q'
    · exact (Nat.not_prime_zero hq).elim
    · exact (geom_sum_nat x q').symm
  set S := ∑ j ∈ Finset.range q, x ^ j
  have hS_ne : S ≠ 0 := by
    have h0 : 0 ∈ Finset.range q := Finset.mem_range.mpr hq.pos
    have : 1 ≤ S := by
      calc 1 = x ^ 0 := (pow_zero x).symm
        _ ≤ S := Finset.single_le_sum (f := fun j => x ^ j) (fun _ _ => Nat.zero_le _) h0
    omega
  rw [hgeom, Nat.factorization_mul hx1_ne hS_ne, Finsupp.add_apply]
  suffices hSq : S.factorization q = 1 by omega
  rcases hdvd with ⟨t, ht⟩
  have hxeq : x = q * t + 1 := by omega
  have hq2 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hpow_mod : ∀ j : ℕ, x ^ j % (q ^ 2) = (1 + j * (q * t)) % (q ^ 2) := by
    intro j
    induction j with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.mul_mod, ih, hxeq]
      have hmul : (1 + m * (q * t)) * (q * t + 1) =
          1 + (m + 1) * (q * t) + q ^ 2 * (m * t ^ 2) := by ring
      rw [← Nat.mul_mod, hmul, Nat.add_mul_mod_self_left]
  have hS_mod : S % (q ^ 2) = (∑ j ∈ Finset.range q, (1 + j * (q * t))) % (q ^ 2) := by
    dsimp [S]
    rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    exact Finset.sum_congr rfl fun j _ => hpow_mod j
  have hsum_lin : ∑ j ∈ Finset.range q, (1 + j * (q * t)) =
      q + (∑ j ∈ Finset.range q, j) * (q * t) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    simp
  have hq_odd : Odd q := hq.odd_of_ne_two hqo
  have htri_dvd : q ∣ ∑ j ∈ Finset.range q, j := by
    have h2 : (∑ j ∈ Finset.range q, j) * 2 = q * (q - 1) :=
      Finset.sum_range_id_mul_two q
    have hq_dvd2 : q ∣ (∑ j ∈ Finset.range q, j) * 2 := ⟨q - 1, h2⟩
    have hcop : Nat.Coprime q 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      rcases hq_odd with ⟨r, rfl⟩
      omega
    exact hcop.dvd_of_dvd_mul_right hq_dvd2
  rcases htri_dvd with ⟨u, hu⟩
  have hS_mod_q : S % (q ^ 2) = q % (q ^ 2) := by
    rw [hS_mod, hsum_lin, hu, show q + q * u * (q * t) = q + q ^ 2 * (u * t) by ring,
      Nat.add_mul_mod_self_left]
  have hq_lt_q2 : q < q ^ 2 := by nlinarith
  rw [Nat.mod_eq_of_lt hq_lt_q2] at hS_mod_q
  have hq_dvd_S : q ∣ S := by
    have : S % q = (S % q ^ 2) % q := by
      rw [sq, Nat.mod_mul_right_mod]
    rw [hS_mod_q, Nat.mod_self] at this
    exact Nat.dvd_of_mod_eq_zero this
  have hq2_ndvd_S : ¬ q ^ 2 ∣ S := by
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    rw [hS_mod_q] at this
    have := hq.pos
    omega
  have hge1 : 1 ≤ S.factorization q := Nat.Prime.factorization_pos_of_dvd hq hS_ne hq_dvd_S
  have hle1 : S.factorization q ≤ 1 := by
    by_contra hgt
    exact hq2_ndvd_S (dvd_trans (Nat.pow_dvd_pow q (by omega)) (Nat.ordProj_dvd S q))
  omega

private lemma lte_odd_prime_coprime {q x m : ℕ} (hq : q.Prime)
    (hx : 1 < x) (hdvd : q ∣ x - 1) (hm : 1 ≤ m) (hnd : ¬ q ∣ m) :
    (x ^ m - 1).factorization q = (x - 1).factorization q := by
  have hx1_ne : x - 1 ≠ 0 := by omega
  rcases m with _ | m'
  · omega
  · have hgeom : x ^ (m' + 1) - 1 = (x - 1) * ∑ j ∈ Finset.range (m' + 1), x ^ j :=
      (geom_sum_nat x m').symm
    set S := ∑ j ∈ Finset.range (m' + 1), x ^ j
    have hS_ne : S ≠ 0 := by
      have h0 : 0 ∈ Finset.range (m' + 1) := Finset.mem_range.mpr (Nat.succ_pos m')
      have : 1 ≤ S := by
        simpa using Finset.single_le_sum (f := fun j => x ^ j) (fun _ _ => Nat.zero_le _) h0
      omega
    rw [hgeom, Nat.factorization_mul hx1_ne hS_ne, Finsupp.add_apply]
    have hxq : x % q = 1 % q := by
      rcases hdvd with ⟨t, ht⟩
      have : x = 1 + q * t := by omega
      rw [this, Nat.add_mul_mod_self_left]
    have hSq : S % q = (m' + 1) % q := by
      dsimp [S]
      rw [Finset.sum_nat_mod]
      have h1 : ∀ j : ℕ, x ^ j % q = 1 % q := by
        intro j
        induction j with
        | zero => simp
        | succ r ihr =>
          rw [pow_succ, Nat.mul_mod, ihr, hxq, Nat.mod_eq_of_lt hq.one_lt]
          simp [Nat.mod_eq_of_lt hq.one_lt]
      have hsum : ∑ j ∈ Finset.range (m' + 1), x ^ j % q =
          ∑ _j ∈ Finset.range (m' + 1), 1 :=
        Finset.sum_congr rfl fun j _ => by rw [h1 j, Nat.mod_eq_of_lt hq.one_lt]
      rw [hsum]
      simp
    have hq_ndvd_S : ¬ q ∣ S := fun hd =>
      hnd (Nat.dvd_of_mod_eq_zero (by rw [← hSq]; exact Nat.mod_eq_zero_of_dvd hd))
    rw [Nat.factorization_eq_zero_of_not_dvd hq_ndvd_S, add_zero]

private lemma lte_odd_prime {q x m : ℕ} (hq : q.Prime) (hqo : q ≠ 2)
    (hx : 1 < x) (hdvd : q ∣ x - 1) (hm : 1 ≤ m) :
    (x ^ m - 1).factorization q = (x - 1).factorization q + m.factorization q := by
  set r := m.factorization q
  set u := m / q ^ r
  have hqr_dvd : q ^ r ∣ m := Nat.ordProj_dvd m q
  have hmu : m = u * q ^ r := (Nat.div_mul_cancel hqr_dvd).symm
  have hu_pos : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h0 | hp
    · rw [h0, zero_mul] at hmu; omega
    · exact hp
  have hu_ndvd : ¬ q ∣ u :=
    Nat.not_dvd_ordCompl hq (by omega)
  have hpow_step : ∀ j : ℕ, (x ^ (q ^ j) - 1).factorization q = (x - 1).factorization q + j := by
    intro j
    induction j with
    | zero => simp
    | succ i ih =>
      have hqi_ne : q ^ i ≠ 0 := pow_ne_zero i hq.ne_zero
      have hxi : 1 < x ^ (q ^ i) := one_lt_pow₀ hx hqi_ne
      have hdi : q ∣ x ^ (q ^ i) - 1 := by
        cases hqi : q ^ i with
        | zero => exact absurd hqi hqi_ne
        | succ n => rw [← geom_sum_nat x n]; exact dvd_mul_of_dvd_left hdvd _
      rw [pow_succ, pow_mul, lte_odd_prime_step hq hqo hxi hdi, ih, add_assoc]
  have hqr_ne : q ^ r ≠ 0 := pow_ne_zero r hq.ne_zero
  have hxr : 1 < x ^ (q ^ r) := one_lt_pow₀ hx hqr_ne
  have hdr : q ∣ x ^ (q ^ r) - 1 := by
    have hqr_pos : 1 ≤ q ^ r := Nat.one_le_pow r q hq.pos
    have : x ^ (q ^ r) - 1 = (x - 1) * ∑ j ∈ Finset.range (q ^ r), x ^ j := by
      cases h : q ^ r with
      | zero => omega
      | succ n => exact (geom_sum_nat x n).symm
    rw [this]
    exact dvd_mul_of_dvd_left hdvd _
  rw [hmu, mul_comm u (q ^ r), pow_mul, lte_odd_prime_coprime hq hxr hdr hu_pos hu_ndvd,
    hpow_step r]

private lemma lte_four {x m : ℕ} (hx : 1 < x) (hdvd : 4 ∣ x - 1) (hm : 1 ≤ m) :
    (x ^ m - 1).factorization 2 = (x - 1).factorization 2 + m.factorization 2 := by
  have hstep : ∀ y : ℕ, 1 < y → 4 ∣ y - 1 →
      (y ^ 2 - 1).factorization 2 = (y - 1).factorization 2 + 1 := by
    intro y hy h4
    have hfac : y ^ 2 - 1 = (y - 1) * (y + 1) := by
      zify [show 1 ≤ y by omega, show 1 ≤ y ^ 2 by nlinarith]; ring
    rw [hfac, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
    have h2 : 2 ∣ y + 1 := by omega
    have hn4 : ¬ 4 ∣ y + 1 := by omega
    have hge : 1 ≤ (y + 1).factorization 2 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) h2
    have hle : (y + 1).factorization 2 ≤ 1 := by
      by_contra hgt
      have h4pow : 2 ^ 2 ∣ 2 ^ (y + 1).factorization 2 := Nat.pow_dvd_pow 2 (by omega)
      exact hn4 (dvd_trans h4pow (Nat.ordProj_dvd (y + 1) 2))
    omega
  have hcop : ∀ y u : ℕ, 1 < y → 4 ∣ y - 1 → 1 ≤ u → ¬ 2 ∣ u →
      (y ^ u - 1).factorization 2 = (y - 1).factorization 2 := by
    intro y u hy h4 hu hnd
    rcases u with _ | u'
    · omega
    · have hgeom : y ^ (u' + 1) - 1 = (y - 1) * ∑ j ∈ Finset.range (u' + 1), y ^ j :=
        (geom_sum_nat y u').symm
      set S := ∑ j ∈ Finset.range (u' + 1), y ^ j
      have hS_ne : S ≠ 0 := by
        have h0 : 0 ∈ Finset.range (u' + 1) := Finset.mem_range.mpr (Nat.succ_pos u')
        have : 1 ≤ S := by
          simpa using Finset.single_le_sum (f := fun j => y ^ j) (fun _ _ => Nat.zero_le _) h0
        omega
      rw [hgeom, Nat.factorization_mul (by omega) hS_ne, Finsupp.add_apply]
      have hy_odd : y % 2 = 1 := by omega
      have hS_odd : ¬ 2 ∣ S := by
        have hmod : S % 2 = (u' + 1) % 2 := by
          dsimp [S]
          rw [Finset.sum_nat_mod]
          have h1 : ∀ j : ℕ, y ^ j % 2 = 1 := by
            intro j
            induction j with
            | zero => simp
            | succ r ihr => rw [pow_succ, Nat.mul_mod, ihr, hy_odd]
          have hs : ∑ j ∈ Finset.range (u' + 1), y ^ j % 2 =
              ∑ _j ∈ Finset.range (u' + 1), 1 := Finset.sum_congr rfl fun j _ => h1 j
          rw [hs]
          simp
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hS_odd, add_zero]
  set r := m.factorization 2
  set u := m / 2 ^ r
  have hmu : m = u * 2 ^ r := (Nat.div_mul_cancel (Nat.ordProj_dvd m 2)).symm
  have hu_pos : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h0 | hp
    · rw [h0, zero_mul] at hmu; omega
    · exact hp
  have hu_nd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hpow : ∀ j : ℕ, (x ^ (2 ^ j) - 1).factorization 2 = (x - 1).factorization 2 + j := by
    intro j
    induction j with
    | zero => simp
    | succ i ih =>
      have hxi : 1 < x ^ (2 ^ i) := one_lt_pow₀ hx (by positivity)
      have h4i : 4 ∣ x ^ (2 ^ i) - 1 := by
        cases h : 2 ^ i with
        | zero => have := Nat.one_le_pow i 2 (by norm_num); omega
        | succ n => rw [← geom_sum_nat x n]; exact dvd_mul_of_dvd_left hdvd _
      rw [pow_succ, pow_mul, hstep _ hxi h4i, ih, add_assoc]
  have hxr : 1 < x ^ (2 ^ r) := one_lt_pow₀ hx (by positivity)
  have h4r : 4 ∣ x ^ (2 ^ r) - 1 := by
    cases h : 2 ^ r with
    | zero => have := Nat.one_le_pow r 2 (by norm_num); omega
    | succ n => rw [← geom_sum_nat x n]; exact dvd_mul_of_dvd_left hdvd _
  rw [hmu, mul_comm u (2 ^ r), pow_mul, hcop _ u hxr h4r hu_pos hu_nd, hpow r]

private lemma divisorSum_factorization_three {p b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hb : 1 ≤ b) :
    (p % 3 = 1 → (divisorSum (p ^ b)).factorization 3 = (b + 1).factorization 3) ∧
    (p % 3 = 2 → b % 2 = 0 → (divisorSum (p ^ b)).factorization 3 = 0) ∧
    (p % 3 = 2 → b % 2 = 1 →
      (divisorSum (p ^ b)).factorization 3 =
        (p + 1).factorization 3 + (b + 1).factorization 3) := by
  have h3p : Nat.Prime 3 := by norm_num
  have hgeom := divisorSum_prime_pow_geom (e := b) hp
  have hs_ne : divisorSum (p ^ b) ≠ 0 := (divisorSum_pos (Nat.one_le_pow b p hp.pos)).ne'
  have hp1_ne : p - 1 ≠ 0 := by omega
  refine ⟨fun h1 => ?_, fun h2 he => ?_, fun h2 ho => ?_⟩
  · have hlte := lte_odd_prime h3p (by norm_num) hp.one_lt (by omega) (show 1 ≤ b + 1 by omega)
    rw [← hgeom, Nat.factorization_mul hp1_ne hs_ne, Finsupp.add_apply] at hlte
    omega
  · have hnd : ¬ 3 ∣ p ^ (b + 1) - 1 := by
      have hmod : p ^ (b + 1) % 3 = 2 := by
        have hpair : ∀ k : ℕ, p ^ (2 * k + 1) % 3 = 2 := by
          intro k
          induction k with
          | zero => simpa using h2
          | succ r ihr =>
            rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by ring, pow_add, Nat.mul_mod, ihr,
              sq, Nat.mul_mod p p, h2]
        rw [show b + 1 = 2 * (b / 2) + 1 by omega]
        exact hpair (b / 2)
      omega
    have hnds : ¬ 3 ∣ divisorSum (p ^ b) := fun hd =>
      hnd (hgeom ▸ dvd_mul_of_dvd_right hd (p - 1))
    exact Nat.factorization_eq_zero_of_not_dvd hnds
  · set s := (b + 1) / 2
    have hbs : b + 1 = 2 * s := by omega
    have hs1 : 1 ≤ s := by omega
    have hp2_gt : 1 < p ^ 2 := by nlinarith
    have h3_p2 : 3 ∣ p ^ 2 - 1 := by
      have : p ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod, h2]
      omega
    have hlte := lte_odd_prime h3p (by norm_num) hp2_gt h3_p2 hs1
    rw [← pow_mul, ← hbs, ← hgeom, Nat.factorization_mul hp1_ne hs_ne, Finsupp.add_apply] at hlte
    have hp2_fac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
      zify [show 1 ≤ p by have := hp.pos; omega,
        show 1 ≤ p ^ 2 by have := hp.pos; nlinarith]; ring
    rw [hp2_fac, Nat.factorization_mul hp1_ne (by omega), Finsupp.add_apply] at hlte
    have hs_fac : (b + 1).factorization 3 = s.factorization 3 := by
      rw [hbs, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by norm_num), zero_add]
    omega

/-- Universal Lifting-the-Exponent bound on prime-power divisor sums: for all distinct primes
`p ≠ q` and every exponent `e ≥ 0`, `q ^ v_q(σ(p ^ e)) ≤ max(p + 1, p ^ (q - 1)) * (e + 1)`. -/
theorem divisorSum_prime_pow_factorization_bound (p q e : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    q ^ ((divisorSum (p ^ e)).factorization q) ≤ max (p + 1) (p ^ (q - 1)) * (e + 1) := by
  have hs_ne : divisorSum (p ^ e) ≠ 0 := (divisorSum_pos (Nat.one_le_pow e p hp.pos)).ne'
  have hp1_ne : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hgeom := divisorSum_prime_pow_geom (e := e) hp
  by_cases hq2 : q = 2
  · subst hq2
    have hpo : p ≠ 2 := hne
    by_cases hev : Even e
    · have hodd : Odd (divisorSum (p ^ e)) := (divisorSum_prime_pow_odd_iff hp hpo).mpr hev
      have hnd : ¬ 2 ∣ divisorSum (p ^ e) := by rcases hodd with ⟨r, hr⟩; omega
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
      have h1 : 1 ≤ max (p + 1) (p ^ 1) := le_trans (by omega) (le_max_left _ _)
      nlinarith
    · have he_odd : e % 2 = 1 := by
        rw [Nat.even_iff] at hev
        omega
      set s := (e + 1) / 2
      have hes : e + 1 = 2 * s := by omega
      have hs1 : 1 ≤ s := by omega
      have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hpo
      have h4 : 4 ∣ p ^ 2 - 1 := by
        have h1 : 2 ∣ p - 1 := by omega
        have h2 : 2 ∣ p + 1 := by omega
        rcases h1 with ⟨a, ha⟩
        rcases h2 with ⟨b, hb⟩
        refine ⟨a * b, ?_⟩
        have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
          zify [show 1 ≤ p by have := hp.pos; omega,
            show 1 ≤ p ^ 2 by have := hp.pos; nlinarith]; ring
        rw [hfac, ha, hb]
        ring
      have hp2_gt : 1 < p ^ 2 := by have := hp.two_le; nlinarith
      have hlte := lte_four hp2_gt h4 hs1
      rw [← pow_mul, ← hes, ← hgeom, Nat.factorization_mul hp1_ne hs_ne,
        Finsupp.add_apply] at hlte
      have hp2_fac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
        zify [show 1 ≤ p by have := hp.pos; omega,
          show 1 ≤ p ^ 2 by have := hp.pos; nlinarith]; ring
      rw [hp2_fac, Nat.factorization_mul hp1_ne (by omega), Finsupp.add_apply] at hlte
      have hv_eq : (divisorSum (p ^ e)).factorization 2 =
          (p + 1).factorization 2 + s.factorization 2 := by omega
      rw [hv_eq, pow_add]
      have h1 : 2 ^ (p + 1).factorization 2 ≤ p + 1 :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (p + 1) 2)
      have h2 : 2 ^ s.factorization 2 ≤ e + 1 :=
        le_trans (Nat.le_of_dvd hs1 (Nat.ordProj_dvd s 2)) (by omega)
      calc 2 ^ (p + 1).factorization 2 * 2 ^ s.factorization 2
          ≤ (p + 1) * (e + 1) := Nat.mul_le_mul h1 h2
        _ ≤ max (p + 1) (p ^ (2 - 1)) * (e + 1) := Nat.mul_le_mul_right _ (le_max_left _ _)
  · by_cases hqp1 : q ∣ p - 1
    · have hlte := lte_odd_prime hq hq2 hp.one_lt hqp1 (show 1 ≤ e + 1 by omega)
      rw [← hgeom, Nat.factorization_mul hp1_ne hs_ne, Finsupp.add_apply] at hlte
      have hv : (divisorSum (p ^ e)).factorization q = (e + 1).factorization q := by omega
      rw [hv]
      have h1 : q ^ (e + 1).factorization q ≤ e + 1 :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (e + 1) q)
      have h2 : 1 ≤ max (p + 1) (p ^ (q - 1)) :=
        le_trans (by have := hp.pos; omega) (le_max_left _ _)
      calc q ^ (e + 1).factorization q = 1 * q ^ (e + 1).factorization q := (one_mul _).symm
        _ ≤ max (p + 1) (p ^ (q - 1)) * (e + 1) := Nat.mul_le_mul h2 h1
    · by_cases hqpe : q ∣ p ^ (e + 1) - 1
      · have hpz : (p : ZMod q) ≠ 0 := by
          intro h0
          rw [ZMod.natCast_eq_zero_iff] at h0
          exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h0).symm
        have hfermat : (p : ZMod q) ^ (q - 1) = 1 := by
          have hpowq : ∀ n : ℕ, (n : ZMod q) ^ q = (n : ZMod q) := by
            intro n
            induction n with
            | zero => rw [Nat.cast_zero, zero_pow hq.ne_zero]
            | succ k ih =>
              have hbin : ((k : ZMod q) + 1) ^ q = (k : ZMod q) ^ q + 1 := by
                rw [add_pow]
                have hsplit : Finset.range (q + 1) = insert 0 (insert q (Finset.Ioo 0 q)) := by
                  ext i
                  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
                  have := hq.pos; omega
                rw [hsplit, Finset.sum_insert (by simp [hq.ne_zero.symm]),
                  Finset.sum_insert (by simp)]
                have hmid : ∑ m ∈ Finset.Ioo 0 q,
                    (k : ZMod q) ^ m * (1 : ZMod q) ^ (q - m) * (Nat.choose q m : ZMod q) = 0 :=
                  Finset.sum_eq_zero fun m hm => by
                    rcases Finset.mem_Ioo.mp hm with ⟨hm0, hmq⟩
                    have hdv : q ∣ Nat.choose q m := by
                      have hfm : Nat.choose q m * (m.factorial * (q - m).factorial) =
                          q.factorial := by
                        rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hmq.le]
                      have hqf : q ∣ Nat.choose q m * (m.factorial * (q - m).factorial) :=
                        hfm ▸ Nat.dvd_factorial hq.pos le_rfl
                      have hndf : ∀ t : ℕ, t < q → ¬ q ∣ t.factorial := by
                        intro t
                        induction t with
                        | zero => intro _ hd; exact hq.not_dvd_one hd
                        | succ j ihj =>
                          intro hj hd
                          rw [Nat.factorial_succ] at hd
                          rcases hq.dvd_mul.mp hd with h1 | h2
                          · have := Nat.le_of_dvd (by omega) h1; omega
                          · exact ihj (by omega) h2
                      have hnd1 : ¬ q ∣ m.factorial := hndf m hmq
                      have hnd2 : ¬ q ∣ (q - m).factorial := hndf (q - m) (by omega)
                      exact (hq.dvd_mul.mp hqf).resolve_right fun h =>
                        (hq.dvd_mul.mp h).elim hnd1 hnd2
                    rw [(ZMod.natCast_eq_zero_iff _ q).mpr hdv, mul_zero]
                rw [hmid]; simp [add_comm]
              push_cast; rw [hbin, ih]
          have hqdv : q ∣ p ^ q - p := by
            have hp_le : p ≤ p ^ q := Nat.le_self_pow hq.ne_zero p
            have hz : ((p ^ q - p : ℕ) : ZMod q) = 0 := by
              rw [Nat.cast_sub hp_le, Nat.cast_pow, hpowq p, sub_self]
            exact (ZMod.natCast_eq_zero_iff _ q).mp hz
          have hfac_pq : p ^ q - p = p * (p ^ (q - 1) - 1) := by
            rw [Nat.mul_sub_one, ← pow_succ', Nat.sub_add_cancel hq.pos]
          have hcop_qp : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr hne.symm
          have hqdv1 : q ∣ p ^ (q - 1) - 1 := hcop_qp.dvd_of_dvd_mul_left (hfac_pq ▸ hqdv)
          have h1le : 1 ≤ p ^ (q - 1) := Nat.one_le_pow _ _ hp.pos
          have hz1 : ((p ^ (q - 1) - 1 : ℕ) : ZMod q) = 0 :=
            (ZMod.natCast_eq_zero_iff _ q).mpr hqdv1
          rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one] at hz1
          exact sub_eq_zero.mp hz1
        have hpe_z : (p : ZMod q) ^ (e + 1) = 1 := by
          rcases hqpe with ⟨t, ht⟩
          have hp_pos : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
          have heq : p ^ (e + 1) = 1 + q * t := by omega
          rw [← Nat.cast_pow, heq]
          push_cast
          simp
        set d := Nat.gcd (e + 1) (q - 1)
        have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left _ (by omega)
        have hd_z : (p : ZMod q) ^ d = 1 := by
          have hd1 : orderOf (p : ZMod q) ∣ e + 1 := orderOf_dvd_of_pow_eq_one hpe_z
          have hd2 : orderOf (p : ZMod q) ∣ q - 1 := orderOf_dvd_of_pow_eq_one hfermat
          rcases Nat.dvd_gcd hd1 hd2 with ⟨k, hk⟩
          change (p : ZMod q) ^ Nat.gcd (e + 1) (q - 1) = 1
          rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
        have hq_pd : q ∣ p ^ d - 1 := by
          have h1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp.pos
          have hsub : ((p ^ d - 1 : ℕ) : ZMod q) = 0 := by
            rw [Nat.cast_sub h1, Nat.cast_pow, hd_z, Nat.cast_one, sub_self]
          exact (ZMod.natCast_eq_zero_iff (p ^ d - 1) q).mp hsub
        set s := (e + 1) / d
        have hes : e + 1 = d * s := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
        have hs1 : 1 ≤ s := by
          rcases Nat.eq_zero_or_pos s with h0 | hsp
          · rw [h0, mul_zero] at hes; omega
          · exact hsp
        have hpd_gt : 1 < p ^ d := one_lt_pow₀ hp.one_lt (by omega)
        have hlte := lte_odd_prime hq hq2 hpd_gt hq_pd hs1
        rw [← pow_mul, ← hes, ← hgeom, Nat.factorization_mul hp1_ne hs_ne,
          Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hqp1, zero_add] at hlte
        rw [hlte, pow_add]
        have hd_le : d ≤ q - 1 :=
          Nat.le_of_dvd (by have := hq.two_le; omega) (Nat.gcd_dvd_right _ _)
        have h1 : q ^ (p ^ d - 1).factorization q ≤ p ^ (q - 1) := by
          calc q ^ (p ^ d - 1).factorization q ≤ p ^ d - 1 :=
              Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (p ^ d - 1) q)
            _ ≤ p ^ d := Nat.sub_le _ _
            _ ≤ p ^ (q - 1) := Nat.pow_le_pow_right hp.pos hd_le
        have h2 : q ^ s.factorization q ≤ e + 1 :=
          le_trans (Nat.le_of_dvd hs1 (Nat.ordProj_dvd s q))
            (Nat.le_of_dvd (by omega) ⟨d, by rw [hes, mul_comm]⟩)
        calc q ^ (p ^ d - 1).factorization q * q ^ s.factorization q
            ≤ p ^ (q - 1) * (e + 1) := Nat.mul_le_mul h1 h2
          _ ≤ max (p + 1) (p ^ (q - 1)) * (e + 1) := Nat.mul_le_mul_right _ (le_max_right _ _)
      · have hnds : ¬ q ∣ divisorSum (p ^ e) := fun hd =>
          hqpe (hgeom ▸ dvd_mul_of_dvd_right hd (p - 1))
        rw [Nat.factorization_eq_zero_of_not_dvd hnds, pow_zero]
        have h1 : 1 ≤ max (p + 1) (p ^ (q - 1)) :=
          le_trans (by have := hp.pos; omega) (le_max_left _ _)
        nlinarith

private lemma isA388277_117 : IsA388277 117 := by
  have hodd : Odd 117 := ⟨58, rfl⟩
  have hfac : (117 : ℕ) = 3 ^ 2 * 13 := by norm_num
  have hcop : Nat.Coprime (3 ^ 2) 13 := by norm_num
  have h3p : Nat.Prime 3 := by norm_num
  have h13p : Nat.Prime 13 := by norm_num
  have htc : divisorCount (2 * 117) = 12 := by
    rw [divisorCount_two_mul_odd hodd, hfac, divisorCount_mul_of_coprime hcop,
      divisorCount_prime_pow h3p, divisorCount_prime h13p]
  have hts : divisorSum (2 * 117) = 546 := by
    rw [divisorSum_two_mul_odd hodd, hfac, divisorSum_mul_of_coprime hcop,
      divisorSum_prime_pow_eq h3p (s := 13) (by norm_num), divisorSum_prime h13p]
  refine ⟨hodd, ?_⟩
  rw [abundancyNum, htc, hts]
  norm_num

private lemma isA388277_135 : IsA388277 135 := by
  have hodd : Odd 135 := ⟨67, rfl⟩
  have hfac : (135 : ℕ) = 3 ^ 3 * 5 := by norm_num
  have hcop : Nat.Coprime (3 ^ 3) 5 := by norm_num
  have h3p : Nat.Prime 3 := by norm_num
  have h5p : Nat.Prime 5 := by norm_num
  have htc : divisorCount (2 * 135) = 16 := by
    rw [divisorCount_two_mul_odd hodd, hfac, divisorCount_mul_of_coprime hcop,
      divisorCount_prime_pow h3p, divisorCount_prime h5p]
  have hts : divisorSum (2 * 135) = 720 := by
    rw [divisorSum_two_mul_odd hodd, hfac, divisorSum_mul_of_coprime hcop,
      divisorSum_prime_pow_eq h3p (s := 40) (by norm_num), divisorSum_prime h5p]
  refine ⟨hodd, ?_⟩
  rw [abundancyNum, htc, hts]
  norm_num

private lemma not_isA388277_three_pow_prime_pow {a p b s3 sp : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hs3 : (3 - 1) * s3 = 3 ^ (a + 1) - 1)
    (hsp : (p - 1) * sp = p ^ (b + 1) - 1)
    (hgt : 2 * ((a + 1) * (b + 1)) * Nat.gcd (2 * (3 ^ a * p ^ b)) (3 * (s3 * sp)) <
      3 * (s3 * sp)) :
    ¬ IsA388277 (3 ^ a * p ^ b) := by
  intro hk
  have hmul := isA388277_iff_mul.mp hk
  have h3p : Nat.Prime 3 := by norm_num
  have hcop : Nat.Coprime (3 ^ a) (p ^ b) :=
    ((Nat.coprime_primes h3p hp).mpr (by omega)).pow a b
  have htc : divisorCount (2 * (3 ^ a * p ^ b)) = 2 * ((a + 1) * (b + 1)) := by
    rw [divisorCount_two_mul_odd hmul.1, divisorCount_mul_of_coprime hcop,
      divisorCount_prime_pow h3p, divisorCount_prime_pow hp]
  have hts : divisorSum (2 * (3 ^ a * p ^ b)) = 3 * (s3 * sp) := by
    rw [divisorSum_two_mul_odd hmul.1, divisorSum_mul_of_coprime hcop,
      divisorSum_prime_pow_eq h3p hs3, divisorSum_prime_pow_eq hp hsp]
  rw [htc, hts] at hmul
  exact not_lt_of_ge hmul.2 hgt

private lemma prime_ge_five_dvd_s3 {a p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (a = 1 → ¬ p ∣ 4) ∧
    (a = 2 → p ∣ 13 → p = 13) ∧
    (a = 3 → p ∣ 40 → p = 5) ∧
    (a = 4 → p ∣ 121 → p = 11) ∧
    (a = 5 → p ∣ 364 → p = 7 ∨ p = 13) ∧
    (a = 6 → p ∣ 1093 → p = 1093) ∧
    (a = 7 → p ∣ 3280 → p = 5 ∨ p = 41) ∧
    (a = 8 → p ∣ 9841 → p = 13 ∨ p = 757) := by
  refine ⟨fun _ h => by have := Nat.le_of_dvd (by norm_num) h; omega,
    fun _ h => ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h),
    fun _ h => ?_, fun _ h => ?_, fun _ h => ?_,
    fun _ h => ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h),
    fun _ h => ?_, fun _ h => ?_⟩
  · rw [show (40 : ℕ) = 2 ^ 3 * 5 by norm_num] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h1); omega
    · exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2
  · rw [show (121 : ℕ) = 11 ^ 2 by norm_num] at h
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h)
  · rw [show (364 : ℕ) = 2 ^ 2 * (7 * 13) by norm_num] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h1); omega
    · rcases hp.dvd_mul.mp h2 with h7 | h13
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h13)
  · rw [show (3280 : ℕ) = 2 ^ 4 * (5 * 41) by norm_num] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h1); omega
    · rcases hp.dvd_mul.mp h2 with h5 | h41
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h41)
  · rw [show (9841 : ℕ) = 13 * 757 by norm_num] at h
    rcases hp.dvd_mul.mp h with h13 | h757
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h13)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h757)

private lemma exp_box_subcase1 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h1 : 3 ^ (a + 1) - 1 < 8 * (a + 1) * (b + 1) ^ 2)
    (h2 : 3 * 5 ^ b < 4 * (a + 1) * (b + 1) * 3 ^ a) :
    a ≤ 6 ∧ b ≤ 6 := by
  have hb_bound : ∀ m : ℕ, 9 ≤ m → 2 * (m + 1) ^ 3 ≤ 5 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h5 : 5 ^ (k + 1) = 5 * 5 ^ k := pow_succ' 5 k
      have hcube : (k + 2) ^ 3 ≤ 5 * (k + 1) ^ 3 := by
        have hid : (k + 2) ^ 3 + 4 * k ^ 3 + 9 * k ^ 2 + 3 * k = 5 * (k + 1) ^ 3 + 3 := by ring
        omega
      nlinarith
  have ha_bound : ∀ n : ℕ, 9 ≤ n → 8 * (n + 1) ^ 3 + 1 ≤ 3 ^ (n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h3 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
      have hcube : (k + 2) ^ 3 ≤ 2 * (k + 1) ^ 3 := by
        have hk3 : 9 * k ^ 2 ≤ k ^ 3 := by
          calc 9 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk
            _ = k ^ 3 := by ring
        have hid : (k + 2) ^ 3 + k ^ 3 = 2 * (k + 1) ^ 3 + 6 * k + 6 := by ring
        have h6k : 6 * k + 6 ≤ 9 * k ^ 2 := by nlinarith
        linarith
      nlinarith
  have hnot_both : ¬ (9 ≤ a ∨ 9 ≤ b) := by
    rintro (ha9 | hb9)
    · by_cases hba : b ≤ a
      · have := ha_bound a ha9
        have hbl : (b + 1) ^ 2 ≤ (a + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hmul : 8 * (a + 1) * (b + 1) ^ 2 ≤ 8 * (a + 1) ^ 3 := by nlinarith
        omega
      · have hb9' : 9 ≤ b := by omega
        have hba' : a + 1 ≤ b := by omega
        have h3b : 3 ^ a ≤ 3 ^ (b - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h35 : ∀ m : ℕ, 9 ≤ m → 4 * (m + 1) ^ 2 * 3 ^ (m - 1) ≤ 3 * 5 ^ m := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            have h5 : 5 ^ (k + 1) = 5 * 5 ^ k := pow_succ' 5 k
            have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
              cases k with
              | zero => omega
              | succ r => simp [pow_succ']
            have hsq : 3 * (k + 2) ^ 2 ≤ 5 * (k + 1) ^ 2 := by nlinarith
            have hstep : 4 * (k + 2) ^ 2 * 3 ^ k = 4 * (3 * (k + 2) ^ 2) * 3 ^ (k - 1) := by
              rw [h3k]; ring
            have hstep2 : 4 * (3 * (k + 2) ^ 2) * 3 ^ (k - 1) ≤
                5 * (4 * (k + 1) ^ 2 * 3 ^ (k - 1)) := by
              calc 4 * (3 * (k + 2) ^ 2) * 3 ^ (k - 1)
                  ≤ 4 * (5 * (k + 1) ^ 2) * 3 ^ (k - 1) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hsq)
                _ = 5 * (4 * (k + 1) ^ 2 * 3 ^ (k - 1)) := by ring
            calc 4 * (k + 2) ^ 2 * 3 ^ k
                ≤ 5 * (4 * (k + 1) ^ 2 * 3 ^ (k - 1)) := hstep ▸ hstep2
              _ ≤ 5 * (3 * 5 ^ k) := Nat.mul_le_mul_left 5 ih
              _ = 3 * 5 ^ (k + 1) := by rw [h5]; ring
        have htot := h35 b hb9'
        have hle1 : 4 * (a + 1) * (b + 1) * 3 ^ a ≤ 4 * (b + 1) ^ 2 * 3 ^ (b - 1) := by
          have : 4 * (a + 1) * (b + 1) ≤ 4 * (b + 1) ^ 2 := by nlinarith
          exact Nat.mul_le_mul this h3b
        omega
    · by_cases hab : a + 1 ≤ b
      · have h3b : 3 ^ a ≤ 3 ^ (b - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h35 : ∀ m : ℕ, 9 ≤ m → 4 * (m + 1) ^ 2 * 3 ^ (m - 1) ≤ 3 * 5 ^ m := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            have h5 : 5 ^ (k + 1) = 5 * 5 ^ k := pow_succ' 5 k
            have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
              cases k with
              | zero => omega
              | succ r => simp [pow_succ']
            have hsq : 3 * (k + 2) ^ 2 ≤ 5 * (k + 1) ^ 2 := by nlinarith
            have hstep : 4 * (k + 2) ^ 2 * 3 ^ k = 4 * (3 * (k + 2) ^ 2) * 3 ^ (k - 1) := by
              rw [h3k]; ring
            have hstep2 : 4 * (3 * (k + 2) ^ 2) * 3 ^ (k - 1) ≤
                5 * (4 * (k + 1) ^ 2 * 3 ^ (k - 1)) := by
              calc 4 * (3 * (k + 2) ^ 2) * 3 ^ (k - 1)
                  ≤ 4 * (5 * (k + 1) ^ 2) * 3 ^ (k - 1) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hsq)
                _ = 5 * (4 * (k + 1) ^ 2 * 3 ^ (k - 1)) := by ring
            calc 4 * (k + 2) ^ 2 * 3 ^ k
                ≤ 5 * (4 * (k + 1) ^ 2 * 3 ^ (k - 1)) := hstep ▸ hstep2
              _ ≤ 5 * (3 * 5 ^ k) := Nat.mul_le_mul_left 5 ih
              _ = 3 * 5 ^ (k + 1) := by rw [h5]; ring
        have htot := h35 b hb9
        have hle1 : 4 * (a + 1) * (b + 1) * 3 ^ a ≤ 4 * (b + 1) ^ 2 * 3 ^ (b - 1) :=
          Nat.mul_le_mul (by nlinarith) h3b
        omega
      · have ha9 : 9 ≤ a := by omega
        have := ha_bound a ha9
        have hbl : (b + 1) ^ 2 ≤ (a + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hmul : 8 * (a + 1) * (b + 1) ^ 2 ≤ 8 * (a + 1) ^ 3 := by nlinarith
        omega
  have ha8 : a ≤ 8 := by omega
  have hb8 : b ≤ 8 := by omega
  interval_cases a <;> interval_cases b <;> omega

private lemma exp_box_subcase2 {a b : ℕ} (ha : 1 ≤ a) (hb : 3 ≤ b) (hbo : b % 2 = 1)
    (h1 : ((3 ^ (a + 1) - 1) / 2) ^ 2 < 8 * (a + 1) ^ 3 * (b + 1) ^ 6)
    (h2 : 5 ^ (b - 1) < 2 * (a + 1) * (b + 1) ^ 2) :
    (a ≤ 7 ∧ b = 3) ∨ (a = 8 ∧ b = 5) := by
  have ha_big : ∀ n : ℕ, 16 ≤ n → 32 * (n + 1) ^ 9 ≤ ((3 ^ (n + 1) - 1) / 2) ^ 2 := by
    intro n hn
    suffices h : 6 * (n + 1) ^ 5 ≤ (3 ^ (n + 1) - 1) / 2 by
      have : 32 * (n + 1) ^ 9 ≤ (6 * (n + 1) ^ 5) ^ 2 := by nlinarith
      exact le_trans this (Nat.pow_le_pow_left h 2)
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h3 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
      have h5 : (k + 2) ^ 5 ≤ 2 * (k + 1) ^ 5 := by
        set u := k + 1
        have hu : 17 ≤ u := by omega
        have h1 : 17 * u ^ 4 ≤ u ^ 5 := by
          calc 17 * u ^ 4 ≤ u * u ^ 4 := Nat.mul_le_mul_right _ hu
            _ = u ^ 5 := by ring
        have h2 : u ^ 3 ≤ u ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        have h3' : u ^ 2 ≤ u ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        have h4' : u ≤ u ^ 4 := by
          simpa using Nat.pow_le_pow_right (n := u) (by omega) (show 1 ≤ 4 by norm_num)
        have h5' : 1 ≤ u ^ 4 := Nat.one_le_pow 4 u (by omega)
        have h2' : 10 * u ^ 3 ≤ u ^ 4 := by
          calc 10 * u ^ 3 ≤ u * u ^ 3 := Nat.mul_le_mul_right _ (by omega)
            _ = u ^ 4 := by ring
        have ha1 : 10 * u ^ 2 ≤ u ^ 4 := le_trans
          (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 3))) h2'
        have ha2 : 5 * u ≤ u ^ 4 := by
          have : 5 * u ≤ 10 * u ^ 2 := by nlinarith
          exact le_trans this ha1
        calc (k + 2) ^ 5 = u ^ 5 + 5 * u ^ 4 + 10 * u ^ 3 + 10 * u ^ 2 + 5 * u + 1 := by
              dsimp [u]; ring
          _ ≤ u ^ 5 + 17 * u ^ 4 := by omega
          _ ≤ 2 * u ^ 5 := by omega
      have hmul : 6 * (k + 2) ^ 5 ≤ 12 * (k + 1) ^ 5 := by
        simpa [← mul_assoc] using Nat.mul_le_mul_left 6 h5
      have h2ih : 12 * (k + 1) ^ 5 ≤ (3 ^ (k + 2) - 1) / 2 := by omega
      exact le_trans hmul h2ih
  have hb_big : ∀ m : ℕ, 9 ≤ m → 2 * (m + 1) ^ 3 ≤ 5 ^ (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h5 : 5 ^ k = 5 * 5 ^ (k - 1) := by
        cases k with
        | zero => omega
        | succ r => simp [pow_succ']
      have h3 : (k + 2) ^ 3 ≤ 5 * (k + 1) ^ 3 := by
        have hk3 : 9 * k ^ 2 ≤ k ^ 3 := by
          calc 9 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk
            _ = k ^ 3 := by ring
        have hid : (k + 2) ^ 3 + 4 * k ^ 3 + 9 * k ^ 2 + 3 * k = 5 * (k + 1) ^ 3 + 3 := by ring
        have _ := hk3
        omega
      have hmul : 2 * (k + 2) ^ 3 ≤ 5 * (2 * (k + 1) ^ 3) := by
        calc 2 * (k + 2) ^ 3 ≤ 2 * (5 * (k + 1) ^ 3) := Nat.mul_le_mul_left 2 h3
          _ = 5 * (2 * (k + 1) ^ 3) := by ring
      have hmul2 : 5 * (2 * (k + 1) ^ 3) ≤ 5 * 5 ^ (k - 1) := Nat.mul_le_mul_left 5 ih
      rw [Nat.add_sub_cancel, h5]
      exact le_trans hmul hmul2
  have ha15 : a ≤ 15 := by
    by_contra hgt
    have ha16 : 16 ≤ a := by omega
    by_cases hba : b ≤ a
    · have := ha_big a ha16
      have hpow : (b + 1) ^ 6 ≤ (a + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      have : 8 * (a + 1) ^ 3 * (b + 1) ^ 6 ≤ 8 * (a + 1) ^ 9 := by
        calc 8 * (a + 1) ^ 3 * (b + 1) ^ 6 ≤ 8 * (a + 1) ^ 3 * (a + 1) ^ 6 :=
            Nat.mul_le_mul_left _ hpow
          _ = 8 * (a + 1) ^ 9 := by ring
      have : 8 * (a + 1) ^ 9 ≤ 32 * (a + 1) ^ 9 :=
        Nat.mul_le_mul_right _ (by norm_num)
      omega
    · have hb9 : 9 ≤ b := by omega
      have := hb_big b hb9
      have : 2 * (a + 1) * (b + 1) ^ 2 ≤ 2 * (b + 1) ^ 3 := by nlinarith
      omega
  have hb8 : b ≤ 8 := by
    by_contra hgt
    have hb9 : 9 ≤ b := by omega
    have := hb_big b hb9
    by_cases hab : a ≤ b
    · have : 2 * (a + 1) * (b + 1) ^ 2 ≤ 2 * (b + 1) ^ 3 := by nlinarith
      omega
    · have hb15 : b ≤ 15 := by omega
      interval_cases b <;> omega
  interval_cases b <;> interval_cases a <;> omega

private lemma three_dvd_biprime_box {k a p b : ℕ}
    (hk : IsA388277 k) (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (ha8 : a ≤ 8) (hb6 : b ≤ 6)
    (hkeq : k = 3 ^ a * p ^ b)
    (hs3_eq : 2 * divisorSum (3 ^ a) = 3 ^ (a + 1) - 1)
    (hsp_eq : (p - 1) * divisorSum (p ^ b) = p ^ (b + 1) - 1)
    (hsp_gt : p ^ b < divisorSum (p ^ b))
    (hg3_le_a : Nat.gcd (3 ^ a) (3 * divisorSum (p ^ b)) ≤ 3 ^ a)
    (hmain : 3 * divisorSum (3 ^ a) * divisorSum (p ^ b) ≤
      4 * (a + 1) * (b + 1) * Nat.gcd (3 ^ a) (3 * divisorSum (p ^ b)) *
        Nat.gcd (p ^ b) (divisorSum (3 ^ a)))
    (hstar2 : 3 * divisorSum (p ^ b) ≤ 4 * (a + 1) * (b + 1) * 3 ^ a) :
    k = 117 ∨ k = 135 := by
  set s3 := divisorSum (3 ^ a)
  set sp := divisorSum (p ^ b)
  set g3 := Nat.gcd (3 ^ a) (3 * sp)
  set gp := Nat.gcd (p ^ b) s3
  have _ := ha1; have _ := hb1; have _ := hsp_eq; have _ := hstar2
  by_cases hpdvd : p ∣ s3
  · have hps := prime_ge_five_dvd_s3 (a := a) hp hp5
    have hs3_val : (a = 1 → s3 = 4) ∧ (a = 2 → s3 = 13) ∧ (a = 3 → s3 = 40) ∧
        (a = 4 → s3 = 121) ∧ (a = 5 → s3 = 364) ∧ (a = 6 → s3 = 1093) ∧
        (a = 7 → s3 = 3280) ∧ (a = 8 → s3 = 9841) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro hae; rw [hae] at hs3_eq; omega)
    have hpb_bound : 3 * p ^ b < 4 * (a + 1) * (b + 1) * 3 ^ a := by nlinarith
    interval_cases a
    · exact (hps.1 rfl (hs3_val.1 rfl ▸ hpdvd)).elim
    · have hp13 : p = 13 := hps.2.1 rfl (hs3_val.2.1 rfl ▸ hpdvd)
      subst hp13
      interval_cases b
      · left; rw [hkeq]; norm_num
      all_goals norm_num at hpb_bound
    · have hp5eq : p = 5 := hps.2.2.1 rfl (hs3_val.2.2.1 rfl ▸ hpdvd)
      subst hp5eq
      interval_cases b
      · right; rw [hkeq]; norm_num
      · exact (not_isA388277_three_pow_prime_pow (a := 3) (p := 5) (b := 2)
          (s3 := 40) (sp := 31) hp (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (hkeq ▸ hk)).elim
      · exact (not_isA388277_three_pow_prime_pow (a := 3) (p := 5) (b := 3)
          (s3 := 40) (sp := 156) hp (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (hkeq ▸ hk)).elim
      · exact (not_isA388277_three_pow_prime_pow (a := 3) (p := 5) (b := 4)
          (s3 := 40) (sp := 781) hp (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (hkeq ▸ hk)).elim
      all_goals norm_num at hpb_bound
    · have hp11 : p = 11 := hps.2.2.2.1 rfl (hs3_val.2.2.2.1 rfl ▸ hpdvd)
      subst hp11
      interval_cases b
      · exact (not_isA388277_three_pow_prime_pow (a := 4) (p := 11) (b := 1)
          (s3 := 121) (sp := 12) hp (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (hkeq ▸ hk)).elim
      · exact (not_isA388277_three_pow_prime_pow (a := 4) (p := 11) (b := 2)
          (s3 := 121) (sp := 133) hp (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (hkeq ▸ hk)).elim
      · exact (not_isA388277_three_pow_prime_pow (a := 4) (p := 11) (b := 3)
          (s3 := 121) (sp := 1464) hp (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (hkeq ▸ hk)).elim
      all_goals norm_num at hpb_bound
    · rcases hps.2.2.2.2.1 rfl (hs3_val.2.2.2.2.1 rfl ▸ hpdvd) with rfl | rfl
      · interval_cases b
        · exact (not_isA388277_three_pow_prime_pow (a := 5) (p := 7) (b := 1)
            (s3 := 364) (sp := 8) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        · exact (not_isA388277_three_pow_prime_pow (a := 5) (p := 7) (b := 2)
            (s3 := 364) (sp := 57) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        · exact (not_isA388277_three_pow_prime_pow (a := 5) (p := 7) (b := 3)
            (s3 := 364) (sp := 400) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        · exact (not_isA388277_three_pow_prime_pow (a := 5) (p := 7) (b := 4)
            (s3 := 364) (sp := 2801) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        all_goals norm_num at hpb_bound
      · interval_cases b
        · exact (not_isA388277_three_pow_prime_pow (a := 5) (p := 13) (b := 1)
            (s3 := 364) (sp := 14) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        · exact (not_isA388277_three_pow_prime_pow (a := 5) (p := 13) (b := 2)
            (s3 := 364) (sp := 183) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        · exact (not_isA388277_three_pow_prime_pow (a := 5) (p := 13) (b := 3)
            (s3 := 364) (sp := 2380) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        all_goals norm_num at hpb_bound
    · have hp1093 : p = 1093 := hps.2.2.2.2.2.1 rfl (hs3_val.2.2.2.2.2.1 rfl ▸ hpdvd)
      subst hp1093
      interval_cases b
      · exact (not_isA388277_three_pow_prime_pow (a := 6) (p := 1093) (b := 1)
          (s3 := 1093) (sp := 1094) hp (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (hkeq ▸ hk)).elim
      all_goals norm_num at hpb_bound
    · rcases hps.2.2.2.2.2.2.1 rfl (hs3_val.2.2.2.2.2.2.1 rfl ▸ hpdvd) with rfl | rfl
      · interval_cases b
        · exact (not_isA388277_three_pow_prime_pow (a := 7) (p := 5) (b := 1)
            (s3 := 3280) (sp := 6) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        · exact (not_isA388277_three_pow_prime_pow (a := 7) (p := 5) (b := 2)
            (s3 := 3280) (sp := 31) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        · exact (not_isA388277_three_pow_prime_pow (a := 7) (p := 5) (b := 3)
            (s3 := 3280) (sp := 156) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        · exact (not_isA388277_three_pow_prime_pow (a := 7) (p := 5) (b := 4)
            (s3 := 3280) (sp := 781) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        · exact (not_isA388277_three_pow_prime_pow (a := 7) (p := 5) (b := 5)
            (s3 := 3280) (sp := 3906) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        · exact (not_isA388277_three_pow_prime_pow (a := 7) (p := 5) (b := 6)
            (s3 := 3280) (sp := 19531) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
      · interval_cases b
        · exact (not_isA388277_three_pow_prime_pow (a := 7) (p := 41) (b := 1)
            (s3 := 3280) (sp := 42) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        · exact (not_isA388277_three_pow_prime_pow (a := 7) (p := 41) (b := 2)
            (s3 := 3280) (sp := 1723) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        · exact (not_isA388277_three_pow_prime_pow (a := 7) (p := 41) (b := 3)
            (s3 := 3280) (sp := 70644) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        all_goals norm_num at hpb_bound
    · rcases hps.2.2.2.2.2.2.2 rfl (hs3_val.2.2.2.2.2.2.2 rfl ▸ hpdvd) with rfl | rfl
      · interval_cases b
        · exact (not_isA388277_three_pow_prime_pow (a := 8) (p := 13) (b := 1)
            (s3 := 9841) (sp := 14) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        · exact (not_isA388277_three_pow_prime_pow (a := 8) (p := 13) (b := 2)
            (s3 := 9841) (sp := 183) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        · exact (not_isA388277_three_pow_prime_pow (a := 8) (p := 13) (b := 3)
            (s3 := 9841) (sp := 2380) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        · exact (not_isA388277_three_pow_prime_pow (a := 8) (p := 13) (b := 4)
            (s3 := 9841) (sp := 30941) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        · exact (not_isA388277_three_pow_prime_pow (a := 8) (p := 13) (b := 5)
            (s3 := 9841) (sp := 402234) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        all_goals norm_num at hpb_bound
      · interval_cases b
        · exact (not_isA388277_three_pow_prime_pow (a := 8) (p := 757) (b := 1)
            (s3 := 9841) (sp := 758) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        · exact (not_isA388277_three_pow_prime_pow (a := 8) (p := 757) (b := 2)
            (s3 := 9841) (sp := 573807) hp (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (hkeq ▸ hk)).elim
        all_goals norm_num at hpb_bound
  · exfalso
    have hgp1 : gp = 1 := ((hp.coprime_iff_not_dvd.mpr hpdvd).pow_left b).gcd_eq_one
    have hs3p : 0 < s3 := divisorSum_pos (Nat.one_le_pow a 3 (by norm_num))
    have hpb_small : 3 * s3 * p ^ b < 4 * (a + 1) * (b + 1) * 3 ^ a := by
      have hm' : 3 * s3 * sp ≤ 4 * (a + 1) * (b + 1) * g3 := by
        simpa [hgp1] using hmain
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hsp_gt (by omega))
        (le_trans hm' (Nat.mul_le_mul_left _ hg3_le_a))
    have h5b : 5 ^ b ≤ p ^ b := Nat.pow_le_pow_left hp5 b
    have h3s3 : 2 * s3 = 3 ^ (a + 1) - 1 := hs3_eq
    have h5_ineq : 3 * s3 * 5 ^ b < 4 * (a + 1) * (b + 1) * 3 ^ a := by nlinarith
    have hb2 : b = 1 ∨ b = 2 := by
      interval_cases a <;> interval_cases b <;> omega
    rcases hb2 with hb1e | hb2e
    · have hs3v : s3 = (3 ^ (a + 1) - 1) / 2 := by omega
      have hpb1 : 3 * ((3 ^ (a + 1) - 1) / 2) * p < 4 * (a + 1) * 2 * 3 ^ a := by
        have h0 := hpb_small; rw [hb1e, pow_one, hs3v] at h0; exact h0
      have hp_le : p ≤ 16 := by
        interval_cases a <;> norm_num at hpb1 <;> omega
      have hp_cases : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
        by_contra hnc
        have hbad : p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 12 ∨ p = 14 ∨ p = 15 ∨ p = 16 := by omega
        rcases hbad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp
      have hsp1 : sp = p + 1 := by
        dsimp [sp]; rw [hb1e, pow_one]; exact divisorSum_prime hp
      have h1 : 3 * s3 * (p + 1) ≤ 8 * (a + 1) * g3 := by
        have hm1 : 3 * s3 * (p + 1) ≤ 4 * (a + 1) * (b + 1) * g3 := by
          simpa [hgp1, hsp1] using hmain
        rw [hb1e] at hm1; linarith
      have hg3e : g3 = Nat.gcd (3 ^ a) (3 * (p + 1)) := by dsimp [g3]; rw [hsp1]
      rw [hg3e] at h1
      rcases hp_cases with rfl | rfl | rfl | rfl <;>
        (interval_cases a <;> norm_num at h3s3 h1 <;> omega)
    · have hs3v : s3 = (3 ^ (a + 1) - 1) / 2 := by omega
      have hpb2 : 3 * ((3 ^ (a + 1) - 1) / 2) * p ^ 2 < 4 * (a + 1) * 3 * 3 ^ a := by
        have h0 := hpb_small; rw [hb2e, hs3v] at h0; exact h0
      have hp5_only : p = 5 := by
        have : p ^ 2 ≤ 28 := by interval_cases a <;> norm_num at hpb2 <;> omega
        have : p < 6 := by nlinarith
        omega
      subst hp5_only
      have hsp2 : sp = 31 := by
        change divisorSum (5 ^ b) = 31
        rw [hb2e]; exact divisorSum_prime_pow_eq hp (by norm_num)
      have hg3_3 : g3 = 3 := by
        dsimp [g3]; rw [hsp2]
        rw [show 3 ^ a = 3 * 3 ^ (a - 1) from by rw [← pow_succ']; congr 1; omega,
          show (3 * 31 : ℕ) = 3 * 31 from rfl, Nat.gcd_mul_left]
        have hc : Nat.Coprime (3 ^ (a - 1)) 31 :=
          (by norm_num : Nat.Coprime 3 31).pow_left (a - 1)
        rw [hc.gcd_eq_one, mul_one]
      have hm2 : 3 * s3 * 31 ≤ 4 * (a + 1) * (2 + 1) * 3 := by
        have h0 : 3 * s3 * 31 ≤ 4 * (a + 1) * (b + 1) * 3 := by
          simpa [hgp1, hsp2, hg3_3] using hmain
        rwa [hb2e] at h0
      interval_cases a <;> norm_num at h3s3 hm2 <;> omega

private lemma three_dvd_biprime_b1_a_le {a p v u : ℕ}
    (hp : p.Prime) (ha1 : 1 ≤ a) (hu_pos : 1 ≤ u) (hu : p + 1 = 2 * 3 ^ v * u)
    (hs3_eq : 2 * divisorSum (3 ^ a) = 3 ^ (a + 1) - 1)
    (hstar1 : divisorSum (3 ^ a) * (p + 1) ≤
      8 * (a + 1) * 3 ^ v * Nat.gcd p (divisorSum (3 ^ a))) :
    a ≤ 8 := by
  set s3 := divisorSum (3 ^ a)
  set gp := Nat.gcd p s3
  have _ := ha1
  have hpp : 0 < p := hp.pos
  have hs3_pos : 0 < s3 := divisorSum_pos (Nat.one_le_pow a 3 (by norm_num))
  have hs3_eq' : 2 * s3 = 3 ^ (a + 1) - 1 := hs3_eq
  have h3a_pos : 1 ≤ 3 ^ (a + 1) := Nat.one_le_pow _ _ (by norm_num)
  by_cases hpdvd : p ∣ s3
  · rcases hpdvd with ⟨c, hc⟩
    have hc_pos : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | hcp
      · simp at hc; omega
      · exact hcp
    have hgp_p : gp = p := by change Nat.gcd p s3 = p; rw [hc]; exact Nat.gcd_eq_left ⟨c, rfl⟩
    have hcu : c * u ≤ 4 * (a + 1) := by
      have hst0 : p * c * (2 * 3 ^ v * u) ≤ 8 * (a + 1) * 3 ^ v * p := by
        have h0 := hstar1; rw [hu, hgp_p, hc] at h0; exact h0
      have hpos : 0 < 2 * 3 ^ v * p := by positivity
      have hmul : (2 * 3 ^ v * p) * (c * u) ≤ (2 * 3 ^ v * p) * (4 * (a + 1)) := by
        calc (2 * 3 ^ v * p) * (c * u) = p * c * (2 * 3 ^ v * u) := by ring
          _ ≤ 8 * (a + 1) * 3 ^ v * p := hst0
          _ = (2 * 3 ^ v * p) * (4 * (a + 1)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hpos
    have hva : v ≤ a := by
      by_contra hgt
      have hvge : a + 1 ≤ v := by omega
      have h3le : 3 ^ (a + 1) ≤ 3 ^ v := Nat.pow_le_pow_right (by norm_num) hvge
      have hp_big : 2 * 3 ^ (a + 1) ≤ p + 1 := by
        rw [hu]
        calc 2 * 3 ^ (a + 1) = 2 * 3 ^ (a + 1) * 1 := (mul_one _).symm
          _ ≤ 2 * 3 ^ v * u := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h3le) hu_pos
      have hs3_ge : p ≤ s3 := hc ▸ Nat.le_mul_of_pos_right p hc_pos
      omega
    have h3_diff : 3 ^ (a + 1 - v) ≤ 16 * (a + 1) := by
      have hs3_lt : s3 < 8 * (a + 1) * 3 ^ v := by
        calc s3 = p * c := hc
          _ < (p + 1) * c := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self p) hc_pos
          _ = 2 * 3 ^ v * (c * u) := by rw [hu]; ring
          _ ≤ 2 * 3 ^ v * (4 * (a + 1)) := Nat.mul_le_mul_left _ hcu
          _ = 8 * (a + 1) * 3 ^ v := by ring
      have h3a : 3 ^ (a + 1) ≤ 16 * (a + 1) * 3 ^ v := by linarith [Nat.sub_add_cancel h3a_pos]
      have hsplit : 3 ^ (a + 1) = 3 ^ (a + 1 - v) * 3 ^ v := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit] at h3a
      exact Nat.le_of_mul_le_mul_right h3a (by positivity)
    have hp_dvd_diff : (p : ℤ) ∣ (3 : ℤ) ^ (a + 1 - v) - 2 * (u : ℤ) := by
      have h1 : (p : ℤ) ∣ (3 : ℤ) ^ (a + 1) - 1 := by
        refine ⟨2 * (c : ℤ), ?_⟩
        have hnat : 3 ^ (a + 1) = 2 * (p * c) + 1 := by omega
        have hz : ((3 ^ (a + 1) : ℕ) : ℤ) = ((2 * (p * c) + 1 : ℕ) : ℤ) :=
          congrArg Nat.cast hnat
        push_cast at hz
        linarith
      have h2 : (p : ℤ) ∣ 2 * (u : ℤ) * (3 : ℤ) ^ v - 1 := by
        refine ⟨1, ?_⟩
        have hnat : p + 1 = 2 * 3 ^ v * u := hu
        have hz : ((p + 1 : ℕ) : ℤ) = ((2 * 3 ^ v * u : ℕ) : ℤ) :=
          congrArg Nat.cast hnat
        push_cast at hz
        linarith
      have hsplit : (3 : ℤ) ^ (a + 1) = (3 : ℤ) ^ v * (3 : ℤ) ^ (a + 1 - v) := by
        rw [← pow_add]; congr 1; omega
      have hident : (3 : ℤ) ^ (a + 1 - v) - 2 * (u : ℤ) =
          2 * (u : ℤ) * ((3 : ℤ) ^ (a + 1) - 1) -
            (3 : ℤ) ^ (a + 1 - v) * (2 * (u : ℤ) * (3 : ℤ) ^ v - 1) := by
        rw [hsplit]; ring
      rw [hident]
      exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
    have hdiff_ne : (3 : ℤ) ^ (a + 1 - v) - 2 * (u : ℤ) ≠ 0 := by
      intro h0
      have hnat : 3 ^ (a + 1 - v) = 2 * u := by
        have : ((3 ^ (a + 1 - v) : ℕ) : ℤ) = ((2 * u : ℕ) : ℤ) := by
          push_cast; linarith
        exact_mod_cast this
      have hodd3 : Odd (3 ^ (a + 1 - v)) := Odd.pow (⟨1, rfl⟩ : Odd 3)
      rcases hodd3 with ⟨r, hr⟩
      omega
    have hp_le : p ≤ 16 * (a + 1) := by
      have hnat_dvd : p ∣ ((3 : ℤ) ^ (a + 1 - v) - 2 * (u : ℤ)).natAbs :=
        Int.natCast_dvd.mp hp_dvd_diff
      have habs_pos : 0 < ((3 : ℤ) ^ (a + 1 - v) - 2 * (u : ℤ)).natAbs :=
        Int.natAbs_pos.mpr hdiff_ne
      have hple_abs : p ≤ ((3 : ℤ) ^ (a + 1 - v) - 2 * (u : ℤ)).natAbs :=
        Nat.le_of_dvd habs_pos hnat_dvd
      have habs_le : ((3 : ℤ) ^ (a + 1 - v) - 2 * (u : ℤ)).natAbs ≤ 16 * (a + 1) := by
        have hz3 : (3 : ℤ) ^ (a + 1 - v) ≤ 16 * ((a : ℤ) + 1) := by exact_mod_cast h3_diff
        have hzu : 2 * (u : ℤ) ≤ 8 * ((a : ℤ) + 1) := by
          have : u ≤ 4 * (a + 1) := le_trans (Nat.le_mul_of_pos_left u hc_pos) hcu
          exact_mod_cast (show 2 * u ≤ 8 * (a + 1) by omega)
        have hnn3 : (0 : ℤ) ≤ (3 : ℤ) ^ (a + 1 - v) := by positivity
        have hnnu : (0 : ℤ) ≤ (u : ℤ) := by positivity
        zify; rw [abs_le]; constructor <;> linarith
      exact le_trans hple_abs habs_le
    have hs3_le : s3 ≤ 64 * (a + 1) ^ 2 := by
      have hc_le : c ≤ 4 * (a + 1) := le_trans (Nat.le_mul_of_pos_right c hu_pos) hcu
      calc s3 = p * c := hc
        _ ≤ (16 * (a + 1)) * (4 * (a + 1)) := Nat.mul_le_mul hp_le hc_le
        _ = 64 * (a + 1) ^ 2 := by ring
    have h3_128 : 3 ^ (a + 1) - 1 ≤ 128 * (a + 1) ^ 2 := by omega
    have hbig : ∀ n : ℕ, 8 ≤ n → 128 * (n + 1) ^ 2 + 1 < 3 ^ (n + 1) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have h3m : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
        have hsq : (m + 2) ^ 2 ≤ 3 * (m + 1) ^ 2 := by nlinarith
        calc 128 * (m + 2) ^ 2 + 1 ≤ 3 * (128 * (m + 1) ^ 2 + 1) := by linarith
          _ < 3 * 3 ^ (m + 1) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
          _ = 3 ^ (m + 2) := h3m.symm
    by_contra hgt
    have := hbig a (by omega)
    omega
  · have hgp1 : gp = 1 := (hp.coprime_iff_not_dvd.mpr hpdvd).gcd_eq_one
    have hst1 : s3 * (2 * 3 ^ v * u) ≤ 8 * (a + 1) * 3 ^ v := by
      simpa [hu, hgp1] using hstar1
    have hs3_le : s3 ≤ 4 * (a + 1) := by
      have hpos : 0 < 2 * 3 ^ v := by positivity
      have hmul : (2 * 3 ^ v) * s3 ≤ (2 * 3 ^ v) * (4 * (a + 1)) := by
        calc (2 * 3 ^ v) * s3 = (2 * 3 ^ v) * (s3 * 1) := by ring
          _ ≤ (2 * 3 ^ v) * (s3 * u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu_pos)
          _ = s3 * (2 * 3 ^ v * u) := by ring
          _ ≤ 8 * (a + 1) * 3 ^ v := hst1
          _ = (2 * 3 ^ v) * (4 * (a + 1)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hpos
    by_contra hgt
    have := pow_three_gt a (by omega)
    omega

/-- Complete unconditional classification of all terms of OEIS A388277 divisible by `3` with
exactly two distinct prime factors: `k = 117 = 3^2 * 13` and `k = 135 = 3^3 * 5` are the only
such integers. -/
theorem a388277_three_dvd_biprime_iff (k : ℕ) :
    (IsA388277 k ∧ 3 ∣ k ∧ k.primeFactors.card = 2) ↔ k = 117 ∨ k = 135 := by
  have h3p : Nat.Prime 3 := by norm_num
  constructor
  · rintro ⟨hk, h3k, hcard⟩
    have hmul := isA388277_iff_mul.mp hk
    have hodd := hmul.1
    have hk0 : k ≠ 0 := (Nat.ne_of_gt (odd_pos hodd))
    have h3mem : 3 ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨h3p, h3k, hk0⟩
    have herase : (k.primeFactors.erase 3).card = 1 := by
      rw [Finset.card_erase_of_mem h3mem, hcard]
    rcases Finset.card_eq_one.mp herase with ⟨p, hpeq⟩
    have hpmem : p ∈ k.primeFactors.erase 3 := hpeq ▸ Finset.mem_singleton_self p
    have hpne3 : p ≠ 3 := (Finset.mem_erase.mp hpmem).1
    have hp_in : p ∈ k.primeFactors := (Finset.mem_erase.mp hpmem).2
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_in
    have hp5 : 5 ≤ p := by
      have hp2 : p ≠ 2 := fun h2 => by
        subst h2
        have : 2 ∣ k := Nat.dvd_of_mem_primeFactors hp_in
        rcases hodd with ⟨r, rfl⟩
        omega
      have hp4 : p ≠ 4 := fun h4 => by subst h4; exact (by norm_num : ¬ Nat.Prime 4) hp
      have := hp.two_le
      omega
    have hpf_eq : k.primeFactors = {3, p} := by
      rw [← Finset.insert_erase h3mem, hpeq]
    set a := k.factorization 3
    set b := k.factorization p
    have ha1 : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd h3p hk0 h3k
    have hb1 : 1 ≤ b :=
      Nat.Prime.factorization_pos_of_dvd hp hk0 (Nat.dvd_of_mem_primeFactors hp_in)
    have hkeq : k = 3 ^ a * p ^ b := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hk0, Finsupp.prod,
        Nat.support_factorization, hpf_eq, Finset.prod_pair hpne3.symm]
    have hcop3p : Nat.Coprime (3 ^ a) (p ^ b) :=
      ((Nat.coprime_primes h3p hp).mpr hpne3.symm).pow a b
    set s3 := divisorSum (3 ^ a)
    set sp := divisorSum (p ^ b)
    have hs3_eq : 2 * s3 = 3 ^ (a + 1) - 1 := divisorSum_prime_pow_geom h3p
    have hsp_eq : (p - 1) * sp = p ^ (b + 1) - 1 := divisorSum_prime_pow_geom hp
    have hsp_gt : p ^ b < sp := pow_lt_divisorSum_prime_pow hp hb1
    have hs3_pos : 0 < s3 := divisorSum_pos (Nat.one_le_pow a 3 (by norm_num))
    have hsp_pos : 0 < sp := divisorSum_pos (Nat.one_le_pow b p hp.pos)
    set g3 := Nat.gcd (3 ^ a) (3 * sp)
    set gp := Nat.gcd (p ^ b) s3
    have hgcd_bound : Nat.gcd (2 * k) (divisorSum (2 * k)) ≤ 2 * g3 * gp := by
      rw [divisorSum_two_mul_odd hodd, hkeq, divisorSum_mul_of_coprime hcop3p]
      have hcop2_3 : Nat.Coprime 2 (3 ^ a) := (by norm_num : Nat.Coprime 2 3).pow_right a
      have hcop2_p : Nat.Coprime 2 (p ^ b) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by
          rcases hp.odd_of_ne_two (by omega) with ⟨r, rfl⟩; omega)).pow_right b
      have hcop2_kp : Nat.Coprime 2 (3 ^ a * p ^ b) := hcop2_3.mul_right hcop2_p
      have hd1 : Nat.gcd (2 * (3 ^ a * p ^ b)) (3 * (s3 * sp)) ∣
          Nat.gcd 2 (3 * (s3 * sp)) * Nat.gcd (3 ^ a * p ^ b) (3 * (s3 * sp)) :=
        coprime_gcd_mul_dvd hcop2_kp
      have hd2 : Nat.gcd (3 ^ a * p ^ b) (3 * (s3 * sp)) ∣
          Nat.gcd (3 ^ a) (3 * (s3 * sp)) * Nat.gcd (p ^ b) (3 * (s3 * sp)) :=
        coprime_gcd_mul_dvd hcop3p
      have he3 : Nat.gcd (3 ^ a) (3 * (s3 * sp)) = g3 := by
        rw [show 3 * (s3 * sp) = s3 * (3 * sp) by ring]
        have hc : Nat.Coprime (3 ^ a) s3 := (coprime_prime_divisorSum_prime_pow h3p).pow_left a
        exact coprime_gcd_mul_right hc
      have hep : Nat.gcd (p ^ b) (3 * (s3 * sp)) = gp := by
        rw [show 3 * (s3 * sp) = (3 * sp) * s3 by ring]
        have hc1 : Nat.Coprime (p ^ b) 3 :=
          ((Nat.coprime_primes hp h3p).mpr hpne3).pow_left b
        have hc2 : Nat.Coprime (p ^ b) sp := (coprime_prime_divisorSum_prime_pow hp).pow_left b
        exact coprime_gcd_mul_right (hc1.mul_right hc2)
      rw [he3, hep] at hd2
      have htot : Nat.gcd (2 * (3 ^ a * p ^ b)) (3 * (s3 * sp)) ∣ 2 * (g3 * gp) :=
        dvd_trans hd1 (Nat.mul_dvd_mul (Nat.gcd_dvd_left 2 _) hd2)
      rw [mul_assoc]
      exact Nat.le_of_dvd (Nat.mul_pos (by norm_num)
        (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (Nat.pow_pos (Nat.succ_pos 2)))
          (Nat.gcd_pos_of_pos_left _ (Nat.pow_pos hp.pos)))) htot
    have hmain : 3 * s3 * sp ≤ 4 * (a + 1) * (b + 1) * g3 * gp := by
      have hi := hmul.2
      rw [divisorSum_two_mul_odd hodd, divisorCount_two_mul_odd hodd, hkeq,
        divisorCount_mul_of_coprime hcop3p, divisorCount_prime_pow h3p,
        divisorCount_prime_pow hp, divisorSum_mul_of_coprime hcop3p] at hi
      have hgcd_rw : Nat.gcd (2 * (3 ^ a * p ^ b)) (3 * (s3 * sp)) ≤ 2 * g3 * gp := by
        rwa [divisorSum_two_mul_odd hodd, hkeq, divisorSum_mul_of_coprime hcop3p] at hgcd_bound
      have hstep : 3 * (s3 * sp) ≤ 2 * ((a + 1) * (b + 1)) * (2 * g3 * gp) :=
        le_trans hi (Nat.mul_le_mul_left _ hgcd_rw)
      linarith
    set v := sp.factorization 3
    have hg3_le_v : g3 ≤ 3 * 3 ^ v := by
      have hd : g3 ∣ 3 * 3 ^ v := by
        have h3sp : (3 * sp).factorization 3 = v + 1 := by
          rw [Nat.factorization_mul (by norm_num) hsp_pos.ne', Finsupp.add_apply,
            h3p.factorization_self, add_comm]
        have hg3_3 : ∃ j ≤ a, g3 = 3 ^ j :=
          (Nat.dvd_prime_pow h3p).mp (Nat.gcd_dvd_left (3 ^ a) (3 * sp))
        rcases hg3_3 with ⟨j, _, hj⟩
        have hjle : j ≤ v + 1 := by
          have hd' : 3 ^ j ∣ 3 * sp := hj ▸ Nat.gcd_dvd_right (3 ^ a) (3 * sp)
          rw [← h3sp]
          exact (h3p.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by omega) hsp_pos.ne')).mp hd'
        rw [hj, show 3 * 3 ^ v = 3 ^ (v + 1) from (pow_succ' 3 v).symm]
        exact Nat.pow_dvd_pow 3 hjle
      exact Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos 2) (Nat.pow_pos (Nat.succ_pos 2))) hd
    have hg3_le_a : g3 ≤ 3 ^ a := Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_left _ _)
    have hgp_le_pb : gp ≤ p ^ b := Nat.le_of_dvd (Nat.pow_pos hp.pos) (Nat.gcd_dvd_left _ _)
    have hgp_le_s3 : gp ≤ s3 := Nat.le_of_dvd hs3_pos (Nat.gcd_dvd_right _ _)
    have hstar : s3 * sp ≤ 4 * (a + 1) * (b + 1) * 3 ^ v * gp := by
      have h1 : 3 * s3 * sp ≤ 4 * (a + 1) * (b + 1) * (3 * 3 ^ v) * gp :=
        le_trans hmain (Nat.mul_le_mul_right gp (Nat.mul_le_mul_left _ hg3_le_v))
      have : 3 * (s3 * sp) ≤ 3 * (4 * (a + 1) * (b + 1) * 3 ^ v * gp) := by linarith
      exact Nat.le_of_mul_le_mul_left this (by norm_num)
    have hstar2 : 3 * sp ≤ 4 * (a + 1) * (b + 1) * 3 ^ a := by
      have h1 : 3 * s3 * sp ≤ 4 * (a + 1) * (b + 1) * 3 ^ a * s3 :=
        le_trans hmain (Nat.mul_le_mul (Nat.mul_le_mul_left _ hg3_le_a) hgp_le_s3)
      have : s3 * (3 * sp) ≤ s3 * (4 * (a + 1) * (b + 1) * 3 ^ a) := by linarith
      exact Nat.le_of_mul_le_mul_left this hs3_pos
    have hp_mod3 : p % 3 = 1 ∨ p % 3 = 2 := by
      have h0 : p % 3 ≠ 0 := fun h0 =>
        hpne3 ((Nat.prime_dvd_prime_iff_eq h3p hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    have hv3 := divisorSum_factorization_three hp hp5 hb1
    have hfin_check : a ≤ 8 → b ≤ 6 → k = 117 ∨ k = 135 :=
      fun ha8 hb6 => three_dvd_biprime_box hk hp hp5 ha1 hb1 ha8 hb6 hkeq
        hs3_eq hsp_eq hsp_gt hg3_le_a hmain hstar2
    by_cases hcase1 : p % 3 = 1 ∨ b % 2 = 0
    · have h3v_le : 3 ^ v ≤ b + 1 := by
        rcases hcase1 with h1 | he
        · have hveq : v = (b + 1).factorization 3 := hv3.1 h1
          rw [hveq]
          exact Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (b + 1) 3)
        · by_cases h1 : p % 3 = 1
          · have hveq : v = (b + 1).factorization 3 := hv3.1 h1
            rw [hveq]
            exact Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (b + 1) 3)
          · have hveq : v = 0 := hv3.2.1 (hp_mod3.resolve_left h1) he
            rw [hveq, pow_zero]
            omega
      have hs3_lt : 3 ^ (a + 1) - 1 < 8 * (a + 1) * (b + 1) ^ 2 := by
        have h1 : s3 * sp ≤ 4 * (a + 1) * (b + 1) * (b + 1) * p ^ b :=
          le_trans hstar (Nat.mul_le_mul (Nat.mul_le_mul_left _ h3v_le) hgp_le_pb)
        have h2 : s3 * p ^ b < 4 * (a + 1) * (b + 1) ^ 2 * p ^ b := by
          rw [sq, ← mul_assoc (4 * (a + 1))]
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hsp_gt hs3_pos) h1
        have h8 : 8 * (a + 1) * (b + 1) ^ 2 = 2 * (4 * (a + 1) * (b + 1) ^ 2) := by ring
        exact hs3_eq ▸ h8 ▸ Nat.mul_lt_mul_of_pos_left (Nat.lt_of_mul_lt_mul_right h2) (by omega)
      have h5_lt : 3 * 5 ^ b < 4 * (a + 1) * (b + 1) * 3 ^ a :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
          (lt_of_le_of_lt (Nat.pow_le_pow_left hp5 b) hsp_gt) (Nat.succ_pos 2)) hstar2
      have hab := exp_box_subcase1 ha1 hb1 hs3_lt h5_lt
      exact hfin_check (le_trans hab.1 (by omega)) hab.2
    · have hp2 : p % 3 = 2 := hp_mod3.resolve_left (fun h => hcase1 (Or.inl h))
      have hbo : b % 2 = 1 := by omega
      have hveq : v = (p + 1).factorization 3 + (b + 1).factorization 3 := hv3.2.2 hp2 hbo
      have hp_even : 2 ∣ p + 1 := by
        rcases hp.odd_of_ne_two (by omega) with ⟨r, rfl⟩; exact ⟨r + 1, by omega⟩
      have h3w_dvd : 2 * 3 ^ (p + 1).factorization 3 ∣ p + 1 :=
        ((Nat.coprime_primes Nat.prime_two h3p).mpr (by omega)).pow_right _
          |>.mul_dvd_of_dvd_of_dvd hp_even (Nat.ordProj_dvd (p + 1) 3)
      rcases eq_or_lt_of_le hb1 with hb_eq | hb2
      · have hb1' : b = 1 := hb_eq.symm
        have hsp1 : sp = p + 1 := by dsimp [sp]; rw [hb1', pow_one]; exact divisorSum_prime hp
        have hveq1 : v = (p + 1).factorization 3 := by
          rw [hveq, hb1', Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by omega), add_zero]
        rcases h3w_dvd with ⟨u, hu⟩
        rw [← hveq1] at hu
        have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hu; omega
        have hstar1 : s3 * (p + 1) ≤ 8 * (a + 1) * 3 ^ v * Nat.gcd p s3 := by
          have h0 : s3 * (p + 1) ≤ 4 * (a + 1) * (b + 1) * 3 ^ v * gp := by rwa [hsp1] at hstar
          have hgp_rw : gp = Nat.gcd p s3 := by dsimp [gp]; rw [hb1', pow_one]
          rwa [hgp_rw, hb1', show 4 * (a + 1) * (1 + 1) = 8 * (a + 1) by omega] at h0
        exact hfin_check (three_dvd_biprime_b1_a_le hp ha1 hu_pos hu hs3_eq hstar1) (by omega)
      · have hb3 : 3 ≤ b := by omega
        have h3v_bound : 2 * 3 ^ v ≤ (p + 1) * (b + 1) := by
          rw [hveq, pow_add, ← mul_assoc]
          exact Nat.mul_le_mul (Nat.le_of_dvd (Nat.succ_pos p) h3w_dvd)
            (Nat.le_of_dvd (Nat.succ_pos b) (Nat.ordProj_dvd (b + 1) 3))
        have hp_split : p ^ b = p * p ^ (b - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have hsp_pair : (p + 1) * p ^ (b - 1) < sp := by
          change (p + 1) * p ^ (b - 1) < divisorSum (p ^ b)
          rw [divisorSum_prime_pow hp]
          have hsub3 : ({0, b - 1, b} : Finset ℕ) ⊆ Finset.range (b + 1) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
            omega
          have hsum3 := Finset.sum_le_sum_of_subset (f := fun j => p ^ j) hsub3
          have h0not : (0 : ℕ) ∉ ({b - 1, b} : Finset ℕ) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          rw [Finset.sum_insert h0not, Finset.sum_pair (by omega), pow_zero, hp_split] at hsum3
          have hmul1 : (p + 1) * p ^ (b - 1) = p * p ^ (b - 1) + p ^ (b - 1) := by ring
          omega
        have hK_eq : 4 * (a + 1) * (b + 1) * ((p + 1) * (b + 1)) =
            (p + 1) * (4 * (a + 1) * (b + 1) ^ 2) := by ring
        have hpb1_lt : p ^ (b - 1) < 2 * (a + 1) * (b + 1) ^ 2 := by
          have h1 : s3 * sp ≤ 4 * (a + 1) * (b + 1) * 3 ^ v * s3 :=
            le_trans hstar (Nat.mul_le_mul_left _ hgp_le_s3)
          have h2 : 2 * (s3 * sp) ≤ 4 * (a + 1) * (b + 1) * ((p + 1) * (b + 1)) * s3 := by
            have h1' : 4 * (a + 1) * (b + 1) * (2 * 3 ^ v) * s3 =
                2 * (4 * (a + 1) * (b + 1) * 3 ^ v * s3) := by ring
            exact le_trans (Nat.mul_le_mul_left 2 h1) (h1' ▸
              Nat.mul_le_mul_right s3 (Nat.mul_le_mul_left _ h3v_bound))
          have h3 : (s3 * (p + 1)) * (2 * p ^ (b - 1)) <
              (s3 * (p + 1)) * (4 * (a + 1) * (b + 1) ^ 2) := by
            have hlt : 2 * (s3 * ((p + 1) * p ^ (b - 1))) < 2 * (s3 * sp) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_pos_left hsp_pair hs3_pos) (Nat.succ_pos 1)
            have hl : (s3 * (p + 1)) * (2 * p ^ (b - 1)) =
                2 * (s3 * ((p + 1) * p ^ (b - 1))) := by ring
            have hr : 4 * (a + 1) * (b + 1) * ((p + 1) * (b + 1)) * s3 =
                (s3 * (p + 1)) * (4 * (a + 1) * (b + 1) ^ 2) := by rw [hK_eq]; ring
            exact hl ▸ hr ▸ lt_of_lt_of_le hlt h2
          have h4 : 2 * p ^ (b - 1) < 2 * (2 * (a + 1) * (b + 1) ^ 2) := by
            convert Nat.lt_of_mul_lt_mul_left h3 using 1; ring
          exact Nat.lt_of_mul_lt_mul_left h4
        have hs3_lt_p : s3 < 2 * (a + 1) * (b + 1) ^ 2 * p := by
          have h1 : s3 * sp ≤ 4 * (a + 1) * (b + 1) * 3 ^ v * p ^ b :=
            le_trans hstar (Nat.mul_le_mul_left _ hgp_le_pb)
          have h2 : 2 * (s3 * sp) ≤ 4 * (a + 1) * (b + 1) * ((p + 1) * (b + 1)) * p ^ b := by
            have h1' : 4 * (a + 1) * (b + 1) * (2 * 3 ^ v) * p ^ b =
                2 * (4 * (a + 1) * (b + 1) * 3 ^ v * p ^ b) := by ring
            exact le_trans (Nat.mul_le_mul_left 2 h1) (h1' ▸
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3v_bound))
          have h3 : ((p + 1) * p ^ (b - 1)) * (2 * s3) <
              ((p + 1) * p ^ (b - 1)) * (4 * (a + 1) * (b + 1) ^ 2 * p) := by
            have hlt : 2 * (s3 * ((p + 1) * p ^ (b - 1))) < 2 * (s3 * sp) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_pos_left hsp_pair hs3_pos) (Nat.succ_pos 1)
            have hl : ((p + 1) * p ^ (b - 1)) * (2 * s3) =
                2 * (s3 * ((p + 1) * p ^ (b - 1))) := by ring
            have hr : 4 * (a + 1) * (b + 1) * ((p + 1) * (b + 1)) * p ^ b =
                ((p + 1) * p ^ (b - 1)) * (4 * (a + 1) * (b + 1) ^ 2 * p) := by
              rw [hK_eq, hp_split]; ring
            exact hl ▸ hr ▸ lt_of_lt_of_le hlt h2
          have h4 : 2 * s3 < 2 * (2 * (a + 1) * (b + 1) ^ 2 * p) := by
            convert Nat.lt_of_mul_lt_mul_left h3 using 1; ring
          exact Nat.lt_of_mul_lt_mul_left h4
        have hp2_lt : p ^ 2 < 2 * (a + 1) * (b + 1) ^ 2 :=
          lt_of_le_of_lt (Nat.pow_le_pow_right hp.pos (by omega)) hpb1_lt
        have h5_lt : 5 ^ (b - 1) < 2 * (a + 1) * (b + 1) ^ 2 :=
          lt_of_le_of_lt (Nat.pow_le_pow_left hp5 (b - 1)) hpb1_lt
        have hs3_sq : ((3 ^ (a + 1) - 1) / 2) ^ 2 < 8 * (a + 1) ^ 3 * (b + 1) ^ 6 := by
          have hs3_div : s3 = (3 ^ (a + 1) - 1) / 2 := by omega
          have hpos4 : 0 < 4 * (a + 1) ^ 2 * (b + 1) ^ 4 :=
            Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 3) (Nat.pow_pos (Nat.succ_pos a)))
              (Nat.pow_pos (Nat.succ_pos b))
          rw [← hs3_div]
          calc s3 ^ 2 < (2 * (a + 1) * (b + 1) ^ 2 * p) ^ 2 :=
              Nat.pow_lt_pow_left hs3_lt_p (by omega)
            _ = 4 * (a + 1) ^ 2 * (b + 1) ^ 4 * p ^ 2 := by ring
            _ < 4 * (a + 1) ^ 2 * (b + 1) ^ 4 * (2 * (a + 1) * (b + 1) ^ 2) :=
              Nat.mul_lt_mul_of_pos_left hp2_lt hpos4
            _ = 8 * (a + 1) ^ 3 * (b + 1) ^ 6 := by ring
        have hab := exp_box_subcase2 ha1 hb3 hbo hs3_sq h5_lt
        exact hfin_check (by omega) (by omega)
  · rintro (rfl | rfl)
    · refine ⟨isA388277_117, by norm_num, ?_⟩
      have hfac : (117 : ℕ) = 3 ^ 2 * 13 := by norm_num
      have hcop : Nat.Coprime (3 ^ 2) 13 := by norm_num
      rw [hfac, hcop.primeFactors_mul, Nat.primeFactors_prime_pow (by norm_num) h3p,
        (show Nat.Prime 13 by norm_num).primeFactors]
      norm_num
    · refine ⟨isA388277_135, by norm_num, ?_⟩
      have hfac : (135 : ℕ) = 3 ^ 3 * 5 := by norm_num
      have hcop : Nat.Coprime (3 ^ 3) 5 := by norm_num
      rw [hfac, hcop.primeFactors_mul, Nat.primeFactors_prime_pow (by norm_num) h3p,
        (show Nat.Prime 5 by norm_num).primeFactors]
      norm_num

private lemma non3_biprime_base {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (hk : IsA388277 (p ^ a * q ^ b)) :
    3 * divisorSum (p ^ a) * divisorSum (q ^ b) ≤
      2 * (a + 1) * (b + 1) *
        Nat.gcd 2 (divisorSum (p ^ a) * divisorSum (q ^ b)) *
        Nat.gcd (p ^ a) (divisorSum (q ^ b)) *
        Nat.gcd (q ^ b) (divisorSum (p ^ a)) := by
  have hmul := isA388277_iff_mul.mp hk
  have hodd := hmul.1
  have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
    ((Nat.coprime_primes hp hq).mpr (by omega)).pow a b
  have hi := hmul.2
  rw [divisorSum_two_mul_odd hodd, divisorCount_two_mul_odd hodd,
    divisorCount_mul_of_coprime hcop, divisorCount_prime_pow hp, divisorCount_prime_pow hq,
    divisorSum_mul_of_coprime hcop] at hi
  set sp := divisorSum (p ^ a)
  set sq := divisorSum (q ^ b)
  have h3p : Nat.Prime 3 := by norm_num
  have hcop3 : Nat.Coprime (2 * (p ^ a * q ^ b)) 3 := by
    refine (h3p.coprime_iff_not_dvd.mpr fun hd => ?_).symm
    rcases h3p.dvd_mul.mp hd with h1 | h2
    · omega
    · rcases h3p.dvd_mul.mp h2 with hpa | hqb
      · have := (Nat.prime_dvd_prime_iff_eq h3p hp).mp (h3p.dvd_of_dvd_pow hpa); omega
      · have := (Nat.prime_dvd_prime_iff_eq h3p hq).mp (h3p.dvd_of_dvd_pow hqb); omega
  have hcop2 : Nat.Coprime 2 (p ^ a * q ^ b) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hodd with ⟨r, hr⟩; omega)
  have hgcd_dvd : Nat.gcd (2 * (p ^ a * q ^ b)) (3 * (sp * sq)) ∣
      Nat.gcd 2 (sp * sq) * (Nat.gcd (p ^ a) sq * Nat.gcd (q ^ b) sp) := by
    rw [coprime_gcd_mul_right hcop3]
    refine dvd_trans (coprime_gcd_mul_dvd hcop2) (Nat.mul_dvd_mul_left _ ?_)
    have hd := coprime_gcd_mul_dvd (k := sp * sq) hcop
    have he1 : Nat.gcd (p ^ a) (sp * sq) = Nat.gcd (p ^ a) sq :=
      coprime_gcd_mul_right ((coprime_prime_divisorSum_prime_pow hp).pow_left a)
    have he2 : Nat.gcd (q ^ b) (sp * sq) = Nat.gcd (q ^ b) sp := by
      rw [mul_comm sp sq]
      exact coprime_gcd_mul_right ((coprime_prime_divisorSum_prime_pow hq).pow_left b)
    rwa [he1, he2] at hd
  have hpos : 0 < Nat.gcd 2 (sp * sq) * (Nat.gcd (p ^ a) sq * Nat.gcd (q ^ b) sp) :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (by norm_num))
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (Nat.one_le_pow a p hp.pos))
        (Nat.gcd_pos_of_pos_left _ (Nat.one_le_pow b q hq.pos)))
  have hle := le_trans hi (Nat.mul_le_mul_left _ (Nat.le_of_dvd hpos hgcd_dvd))
  linarith

private lemma non3_biprime_p_qb {p q m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hm : 1 ≤ m) :
    ¬ IsA388277 (p * q ^ m) := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hpq2 : p + 2 ≤ q := by
    rcases hp_odd with ⟨r, rfl⟩; rcases hq_odd with ⟨s, rfl⟩; omega
  intro hk
  have hbase := non3_biprime_base hp hq hp5 hpq (show 1 ≤ 1 from le_rfl) hm
    (by simpa using hk)
  rw [pow_one, divisorSum_prime hp] at hbase
  have hcop_q : Nat.Coprime (q ^ m) (p + 1) :=
    (hq.coprime_iff_not_dvd.mpr (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)).pow_left m
  rw [hcop_q.gcd_eq_one, mul_one] at hbase
  have hg2 : Nat.gcd 2 ((p + 1) * divisorSum (q ^ m)) ≤ 2 :=
    Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 2 _)
  have hgp : Nat.gcd p (divisorSum (q ^ m)) ≤ p :=
    Nat.le_of_dvd hp.pos (Nat.gcd_dvd_left p _)
  have hsq_gt : 7 ^ m < divisorSum (q ^ m) :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) m) (pow_lt_divisorSum_prime_pow hq hm)
  have h1 : 3 * (p + 1) * divisorSum (q ^ m) ≤ 8 * (m + 1) * p := by
    have hstep : 2 * (1 + 1) * (m + 1) * Nat.gcd 2 ((p + 1) * divisorSum (q ^ m)) *
        Nat.gcd p (divisorSum (q ^ m)) ≤ 2 * (1 + 1) * (m + 1) * 2 * p :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hg2) hgp
    linarith
  have h7 : ∀ t : ℕ, 1 ≤ t → 8 * (t + 1) < 3 * 7 ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ r hr ih =>
      have : 7 ^ (r + 1) = 7 * 7 ^ r := pow_succ' 7 r
      omega
  have := h7 m hm
  nlinarith

private lemma non3_biprime_pa_q {p q a : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (ha : 1 ≤ a) :
    ¬ IsA388277 (p ^ a * q) := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have h_pqb : ∀ m : ℕ, 1 ≤ m → ¬ IsA388277 (p * q ^ m) :=
    fun _ hm => non3_biprime_p_qb hp hq hp5 hpq hm
  intro hk
  have hbase := non3_biprime_base hp hq hp5 hpq ha (show 1 ≤ 1 from le_rfl)
    (by simpa using hk)
  rw [pow_one, divisorSum_prime hq] at hbase
  set sp := divisorSum (p ^ a)
  have hsp_gt : p ^ a < sp := pow_lt_divisorSum_prime_pow hp ha
  have hsp_pos : 0 < sp := divisorSum_pos (Nat.one_le_pow a p hp.pos)
  have hg2 : Nat.gcd 2 (sp * (q + 1)) ≤ 2 :=
    Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 2 _)
  obtain ⟨r, hr_le, hgp_eq⟩ : ∃ r ≤ a, Nat.gcd (p ^ a) (q + 1) = p ^ r := by
    rcases (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ a) (q + 1)) with ⟨r, hr, heq⟩
    exact ⟨r, hr, heq⟩
  have hpr_dvd : p ^ r ∣ q + 1 := hgp_eq ▸ Nat.gcd_dvd_right (p ^ a) (q + 1)
  rcases hpr_dvd with ⟨d, hd⟩
  have hd_even : 2 ∣ d := by
    have h2q : 2 ∣ q + 1 := by rcases hq_odd with ⟨s, rfl⟩; exact ⟨s + 1, by ring⟩
    have hcop : Nat.Coprime 2 (p ^ r) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        rcases hp_odd with ⟨s, rfl⟩; omega)).pow_right r
    exact hcop.dvd_of_dvd_mul_left (hd ▸ h2q)
  have hd2 : 2 ≤ d := by
    rcases hd_even with ⟨t, rfl⟩
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · omega
    · omega
  have hmain : 3 * sp * d ≤ 8 * (a + 1) * Nat.gcd q sp := by
    have hstep : 3 * sp * (p ^ r * d) ≤ 8 * (a + 1) * p ^ r * Nat.gcd q sp := by
      rw [← hd, ← hgp_eq]
      have hm := Nat.mul_le_mul_right (Nat.gcd q sp)
        (Nat.mul_le_mul_right (Nat.gcd (p ^ a) (q + 1))
          (Nat.mul_le_mul_left (2 * (a + 1) * (1 + 1)) hg2))
      linarith
    have hpr_pos : 0 < p ^ r := Nat.one_le_pow r p hp.pos
    have : p ^ r * (3 * sp * d) ≤ p ^ r * (8 * (a + 1) * Nat.gcd q sp) := by linarith
    exact Nat.le_of_mul_le_mul_left this hpr_pos
  by_cases hqdvd : q ∣ sp
  · rcases hqdvd with ⟨c, hc⟩
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | hcp
      · simp at hc; omega
      · exact hcp
    have hgq : Nat.gcd q sp = q := Nat.gcd_eq_left ⟨c, hc⟩
    have hcd : 3 * c * d ≤ 8 * (a + 1) := by
      rw [hgq, hc] at hmain
      have : q * (3 * c * d) ≤ q * (8 * (a + 1)) := by linarith
      exact Nat.le_of_mul_le_mul_left this hq.pos
    have hr_lt : r < a := by
      by_contra hge
      have hreq : r = a := by omega
      have hgeom := divisorSum_prime_pow_geom (e := a) hp
      have hq_ge : 2 * p ^ a ≤ q + 1 := by rw [← hreq]; nlinarith
      have hsp_ge : 2 * p ^ a - 1 ≤ sp := by
        have : q ≤ sp := hc ▸ Nat.le_mul_of_pos_right q hc1
        omega
      have h1 : (p - 1) * (2 * p ^ a - 1) ≤ p ^ (a + 1) - 1 := by
        rw [← hgeom]
        exact Nat.mul_le_mul_left (p - 1) hsp_ge
      have hpa5 : 5 ≤ p ^ a := le_trans hp5 (Nat.le_self_pow (by omega) p)
      have h2 : p ^ (a + 1) = p * p ^ a := pow_succ' p a
      have hp_pa : 1 ≤ p * p ^ a := Nat.mul_pos hp.pos (by omega)
      have h3 : (p - 1) * (2 * p ^ a - 1) + 1 ≤ p * p ^ a := by rw [h2] at h1; omega
      have h4 : (p - 2) * p ^ a ≤ p - 2 := by
        have hsub : (p - 1) * (2 * p ^ a - 1) = (p - 1) * (2 * p ^ a) - (p - 1) :=
          Nat.mul_sub_one (p - 1) (2 * p ^ a)
        have hdist : (p - 1) * (2 * p ^ a) = p * p ^ a + (p - 2) * p ^ a := by
          zify [show 1 ≤ p by omega, show 2 ≤ p by omega]; ring
        rw [hsub, hdist] at h3
        omega
      have h5 : (p - 2) * 5 ≤ (p - 2) * p ^ a := Nat.mul_le_mul_left (p - 2) hpa5
      omega
    have hpar_lt : 3 * p ^ (a - r) < 8 * (a + 1) := by
      have h1 : p ^ a < c * d * p ^ r := by
        calc p ^ a < sp := hsp_gt
          _ = q * c := hc
          _ < (q + 1) * c := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self q) hc1
          _ = c * d * p ^ r := by rw [hd]; ring
      have hsplit : p ^ a = p ^ (a - r) * p ^ r := by rw [← pow_add]; congr 1; omega
      rw [hsplit] at h1
      have h2 : p ^ (a - r) < c * d := Nat.lt_of_mul_lt_mul_right h1
      linarith
    rcases r with _ | _ | r'
    · have h5a : 3 * 5 ^ a < 8 * (a + 1) :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hp5 a))
          (by simpa using hpar_lt)
      have ha1' : a = 1 := by
        have hbig : ∀ n : ℕ, 2 ≤ n → 8 * (n + 1) ≤ 3 * 5 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ m hm ih => have : 5 ^ (m + 1) = 5 * 5 ^ m := pow_succ' 5 m; omega
        by_contra hne
        have := hbig a (by omega)
        omega
      subst ha1'
      exact h_pqb 1 le_rfl (by simpa using hk)
    · have h5a : 3 * 5 ^ (a - 1) < 8 * (a + 1) :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hp5 (a - 1))) hpar_lt
      have ha2 : a = 2 := by
        have hbig : ∀ n : ℕ, 3 ≤ n → 8 * (n + 1) ≤ 3 * 5 ^ (n - 1) := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
            | succ m hm ih =>
              have h5m : 5 ^ m = 5 * 5 ^ (m - 1) := by
                cases m with
                | zero => omega
                | succ t => simp [pow_succ']
              calc 8 * (m + 2) ≤ 5 * (8 * (m + 1)) := by omega
                _ ≤ 5 * (3 * 5 ^ (m - 1)) := Nat.mul_le_mul_left 5 ih
                _ = 3 * 5 ^ m := by rw [h5m]; ring
        by_contra hne
        have := hbig a (by omega)
        omega
      subst ha2
      have hp7 : p = 5 ∨ p = 7 := by
        have hp8 : p < 8 := by norm_num at hpar_lt; omega
        interval_cases p
        · exact Or.inl rfl
        · exfalso; norm_num at hp
        · exact Or.inr rfl
      rcases hp7 with rfl | rfl
      · have hsp31 : sp = 31 := divisorSum_prime_pow_eq hp (by norm_num)
        have hq31 : q = 31 :=
          (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hsp31 ▸ ⟨c, hc⟩)
        omega
      · have hsp57 : sp = 57 := divisorSum_prime_pow_eq hp (by norm_num)
        have hq19 : q = 19 := by
          have h57 : q ∣ 3 * 19 := by
            have : q ∣ 57 := hsp57 ▸ ⟨c, hc⟩
            exact this
          rcases hq.dvd_mul.mp h57 with h3 | h19
          · have := Nat.le_of_dvd (by norm_num) h3; omega
          · exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h19
        omega
    · set r := r' + 2
      have hr2 : 2 ≤ r := by omega
      have hq_dvd_diff : (q : ℤ) ∣ (p : ℤ) ^ (a + 1 - r) - (d : ℤ) := by
        have h1 : (q : ℤ) ∣ (p : ℤ) ^ (a + 1) - 1 := by
          refine ⟨((p - 1 : ℕ) : ℤ) * (c : ℤ), ?_⟩
          have hgeom := divisorSum_prime_pow_geom (e := a) hp
          have hnat : p ^ (a + 1) = (p - 1) * (q * c) + 1 := by
            have : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
            change (p - 1) * sp = p ^ (a + 1) - 1 at hgeom
            rw [hc] at hgeom
            omega
          have hz : ((p ^ (a + 1) : ℕ) : ℤ) = (((p - 1) * (q * c) + 1 : ℕ) : ℤ) :=
            congrArg Nat.cast hnat
          push_cast at hz
          linarith
        have h2 : (q : ℤ) ∣ (d : ℤ) * (p : ℤ) ^ r - 1 := by
          refine ⟨1, ?_⟩
          have hz : ((q + 1 : ℕ) : ℤ) = ((p ^ r * d : ℕ) : ℤ) := congrArg Nat.cast hd
          push_cast at hz
          linarith
        have hsplit : (p : ℤ) ^ (a + 1) = (p : ℤ) ^ r * (p : ℤ) ^ (a + 1 - r) := by
          rw [← pow_add]; congr 1; omega
        have hident : (p : ℤ) ^ (a + 1 - r) - (d : ℤ) =
            (d : ℤ) * ((p : ℤ) ^ (a + 1) - 1) -
              (p : ℤ) ^ (a + 1 - r) * ((d : ℤ) * (p : ℤ) ^ r - 1) := by
          rw [hsplit]; ring
        rw [hident]
        exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
      have hdiff_ne : (p : ℤ) ^ (a + 1 - r) - (d : ℤ) ≠ 0 := by
        intro h0
        have hnat : p ^ (a + 1 - r) = d := by
          have : ((p ^ (a + 1 - r) : ℕ) : ℤ) = (d : ℤ) := by push_cast; linarith
          exact_mod_cast this
        rcases hp_odd.pow (n := a + 1 - r) with ⟨s, hs⟩
        rcases hd_even with ⟨t, ht⟩
        omega
      have hq_le_pow : q ≤ p ^ (a + 1 - r) := by
        have hnat_dvd : q ∣ ((p : ℤ) ^ (a + 1 - r) - (d : ℤ)).natAbs :=
          Int.natCast_dvd.mp hq_dvd_diff
        have hpos : 0 < ((p : ℤ) ^ (a + 1 - r) - (d : ℤ)).natAbs :=
          Int.natAbs_pos.mpr hdiff_ne
        have hq_le_abs : q ≤ ((p : ℤ) ^ (a + 1 - r) - (d : ℤ)).natAbs :=
          Nat.le_of_dvd hpos hnat_dvd
        have hgt_d : d < p ^ (a + 1 - r) := by
          by_contra hle
          have habs_le : ((p : ℤ) ^ (a + 1 - r) - (d : ℤ)).natAbs ≤ d := by
            have hle' : (p : ℤ) ^ (a + 1 - r) ≤ (d : ℤ) := by exact_mod_cast (not_lt.mp hle)
            have hnn : (0 : ℤ) < (p : ℤ) ^ (a + 1 - r) := by positivity
            zify; rw [abs_of_nonpos (by linarith)]; linarith
          have hqd : q ≤ d := le_trans hq_le_abs habs_le
          have hpr25 : 25 ≤ p ^ r :=
            le_trans (by norm_num : 25 ≤ 5 ^ 2)
              (le_trans (Nat.pow_le_pow_left hp5 2) (Nat.pow_le_pow_right hp.pos hr2))
          nlinarith
        have habs_le : ((p : ℤ) ^ (a + 1 - r) - (d : ℤ)).natAbs ≤ p ^ (a + 1 - r) := by
          have hlt' : (d : ℤ) < (p : ℤ) ^ (a + 1 - r) := by exact_mod_cast hgt_d
          have hnn : (0 : ℤ) ≤ (d : ℤ) := by positivity
          zify; rw [abs_of_nonneg (by linarith)]; linarith
        exact le_trans hq_le_abs habs_le
      have hpr1_lt : 3 * p ^ (r - 1) < 4 * (a + 1) := by
        have h1 : p ^ a < c * p ^ (a + 1 - r) := by
          calc p ^ a < sp := hsp_gt
            _ = q * c := hc
            _ ≤ p ^ (a + 1 - r) * c := Nat.mul_le_mul_right c hq_le_pow
            _ = c * p ^ (a + 1 - r) := mul_comm _ _
        have hsplit : p ^ a = p ^ (r - 1) * p ^ (a + 1 - r) := by
          rw [← pow_add]; congr 1; omega
        rw [hsplit] at h1
        have h2 : p ^ (r - 1) < c := Nat.lt_of_mul_lt_mul_right h1
        nlinarith
      have hprod_lt : 9 * 5 ^ (a - 1) < 32 * (a + 1) ^ 2 := by
        have h5 : 5 ^ (a - 1) ≤ p ^ (a - 1) := Nat.pow_le_pow_left hp5 (a - 1)
        have hsp' : p ^ (a - 1) = p ^ (r - 1) * p ^ (a - r) := by
          rw [← pow_add]; congr 1; omega
        have hm : (3 * p ^ (r - 1)) * (3 * p ^ (a - r)) < (4 * (a + 1)) * (8 * (a + 1)) :=
          Nat.mul_lt_mul'' hpr1_lt hpar_lt
        calc 9 * 5 ^ (a - 1) ≤ 9 * p ^ (a - 1) := Nat.mul_le_mul_left 9 h5
          _ = (3 * p ^ (r - 1)) * (3 * p ^ (a - r)) := by rw [hsp']; ring
          _ < (4 * (a + 1)) * (8 * (a + 1)) := hm
          _ = 32 * (a + 1) ^ 2 := by ring
      have ha3 : a = 3 := by
        have hbig : ∀ n : ℕ, 4 ≤ n → 32 * (n + 1) ^ 2 ≤ 9 * 5 ^ (n - 1) := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
            have h5m : 5 ^ m = 5 * 5 ^ (m - 1) := by
              cases m with
              | zero => omega
              | succ t => simp [pow_succ']
            have hsq : (m + 2) ^ 2 ≤ 5 * (m + 1) ^ 2 := by nlinarith
            calc 32 * (m + 2) ^ 2 ≤ 5 * (32 * (m + 1) ^ 2) := by linarith
              _ ≤ 5 * (9 * 5 ^ (m - 1)) := Nat.mul_le_mul_left 5 ih
              _ = 9 * 5 ^ m := by rw [h5m]; ring
        by_contra hne
        have := hbig a (by omega)
        omega
      subst ha3
      have hr2eq : r = 2 := by omega
      have hp5eq : p = 5 := by
        rw [hr2eq] at hpr1_lt
        simp at hpr1_lt
        omega
      subst hp5eq
      have hsp156 : sp = 156 := divisorSum_prime_pow_eq hp (by norm_num)
      have hq13 : q = 13 := by
        have h156 : q ∣ 2 ^ 2 * (3 * 13) := by
          have h0 : q ∣ 156 := hsp156 ▸ ⟨c, hc⟩; exact h0
        rcases hq.dvd_mul.mp h156 with h2 | h39
        · have := Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow h2); omega
        · rcases hq.dvd_mul.mp h39 with h3 | h13
          · have := Nat.le_of_dvd (by norm_num) h3; omega
          · exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h13
      subst hq13
      rw [hr2eq] at hd
      omega
  · have hgq1 : Nat.gcd q sp = 1 := (hq.coprime_iff_not_dvd.mpr hqdvd).gcd_eq_one
    rw [hgq1, mul_one] at hmain
    have h5a : 5 ^ a < sp := lt_of_le_of_lt (Nat.pow_le_pow_left hp5 a) hsp_gt
    have hbig : ∀ n : ℕ, 1 ≤ n → 4 * (n + 1) < 3 * 5 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => have : 5 ^ (m + 1) = 5 * 5 ^ m := pow_succ' 5 m; omega
    have := hbig a ha
    nlinarith

private lemma non3_biprime_p2_q2 {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q) :
    ¬ IsA388277 (p ^ 2 * q ^ 2) := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hpq2 : p + 2 ≤ q := by
    rcases hp_odd with ⟨r, rfl⟩; rcases hq_odd with ⟨s, rfl⟩; omega
  intro hk
  have hbase := non3_biprime_base hp hq hp5 hpq (by norm_num) (by norm_num) hk
  set sp := divisorSum (p ^ 2)
  set sq := divisorSum (q ^ 2)
  have hsp_val : sp = p ^ 2 + p + 1 := by
    dsimp [sp]; rw [divisorSum_prime_pow hp]
    simp [Finset.sum_range_succ]; ring
  have hsq_val : sq = q ^ 2 + q + 1 := by
    dsimp [sq]; rw [divisorSum_prime_pow hq]
    simp [Finset.sum_range_succ]; ring
  have hsp_odd : Odd sp := (divisorSum_prime_pow_odd_iff hp (by omega)).mpr ⟨1, rfl⟩
  have hsq_odd : Odd sq := (divisorSum_prime_pow_odd_iff hq (by omega)).mpr ⟨1, rfl⟩
  have hg2_1 : Nat.gcd 2 (sp * sq) = 1 :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by
      rcases hsp_odd.mul hsq_odd with ⟨r, hr⟩; omega)
  rw [hg2_1, mul_one] at hbase
  have h6 : sp * sq ≤ 6 * Nat.gcd (p ^ 2) sq * Nat.gcd (q ^ 2) sp := by linarith
  have hsp_lt_q2 : sp < q ^ 2 := by nlinarith
  have hgq_cases : Nat.gcd (q ^ 2) sp = 1 ∨ Nat.gcd (q ^ 2) sp = q := by
    rcases (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_left (q ^ 2) sp) with ⟨s, hs, heq⟩
    interval_cases s
    · left; simpa using heq
    · right; simpa using heq
    · exfalso
      have : q ^ 2 ≤ sp := Nat.le_of_dvd (by omega) (heq ▸ Nat.gcd_dvd_right _ _)
      omega
  have hgp_le : Nat.gcd (p ^ 2) sq ≤ p ^ 2 :=
    Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_left _ _)
  rcases hgq_cases with hgq1 | hgqq
  · rw [hgq1, mul_one] at h6
    have : sp * sq ≤ 6 * p ^ 2 := le_trans h6 (Nat.mul_le_mul_left 6 hgp_le)
    nlinarith
  · have hqd : q ∣ sp := hgqq ▸ Nat.gcd_dvd_right (q ^ 2) sp
    rcases hqd with ⟨c, hc⟩
    rcases (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ 2) sq) with ⟨r, hr, hgp_eq⟩
    have hprd : p ^ r ∣ sq := hgp_eq ▸ Nat.gcd_dvd_right (p ^ 2) sq
    rcases hprd with ⟨d, hd⟩
    have hcd : c * d ≤ 6 := by
      rw [hgqq, hgp_eq, hc, hd] at h6
      have hpos : 0 < q * p ^ r := Nat.mul_pos hq.pos (Nat.one_le_pow r p hp.pos)
      have : (q * p ^ r) * (c * d) ≤ (q * p ^ r) * 6 := by linarith
      exact Nat.le_of_mul_le_mul_left this hpos
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | hcp
      · omega
      · exact hcp
    have hd2 : 2 ≤ d := by
      have hpr_le : p ^ r ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos hr
      nlinarith
    interval_cases r
    · simp at hd; nlinarith
    · rw [pow_one] at hd
      have hc3 : c ≤ 3 := by nlinarith
      have h1 : p ^ 2 < q * c := by omega
      have h2 : q ^ 2 < p * d := by nlinarith
      have h3 : p ^ 4 < (q * c) ^ 2 := by
        simpa [← pow_mul] using Nat.pow_lt_pow_left h1 (by norm_num : 2 ≠ 0)
      have h4 : (q * c) ^ 2 < p * (c * (c * d)) := by
        calc (q * c) ^ 2 = q ^ 2 * c ^ 2 := by ring
          _ < (p * d) * c ^ 2 := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
          _ = p * (c * (c * d)) := by ring
      have h5 : c * (c * d) ≤ 18 := by
        calc c * (c * d) ≤ 3 * 6 := Nat.mul_le_mul hc3 hcd
          _ = 18 := by norm_num
      have h6' : p ^ 3 < 18 :=
        lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_left (show p * p ^ 3 < p * (c * (c * d)) by
          have : p * p ^ 3 = p ^ 4 := by ring
          linarith)) h5
      have h125 : 125 ≤ p ^ 3 := by
        simpa using Nat.pow_le_pow_left hp5 3
      omega
    · have hd_odd : d % 2 = 1 := by
        rcases hsq_odd with ⟨s, hs⟩
        rcases hp_odd.pow (n := 2) with ⟨t, ht⟩
        have : (p ^ 2 * d) % 2 = 1 := by omega
        rw [Nat.mul_mod, show p ^ 2 % 2 = 1 by omega, one_mul, Nat.mod_mod] at this
        exact this
      have hd6 : d ≤ 6 := le_trans (Nat.le_mul_of_pos_left d hc1) hcd
      have hd35 : d = 3 ∨ d = 5 := by omega
      rcases hd35 with rfl | rfl
      · have hc12 : c = 1 ∨ c = 2 := by omega
        rcases hc12 with rfl | rfl
        · rw [mul_one] at hc; nlinarith
        · rcases hsp_odd with ⟨s, hs⟩; omega
      · have hc1' : c = 1 := by nlinarith
        subst hc1'
        rw [mul_one] at hc
        nlinarith

/-- Non-multiple-of-`3` biprime obstructions for OEIS A388277: for all primes `5 ≤ p < q` and all
positive exponents `a, b ≥ 1`, none of `p ^ a * q`, `p * q ^ b`, or `p ^ 2 * q ^ b` belongs to
OEIS A388277 (in particular, no non-multiple of `3` of the form `p ^ 2 * q ^ 2` belongs to
OEIS A388277). -/
theorem a388277_non3_biprime_obstructions (p q a b : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ¬ IsA388277 (p * q ^ b) ∧ ¬ IsA388277 (p ^ a * q) ∧
      ¬ IsA388277 (p ^ 2 * q ^ b) ∧ ¬ IsA388277 (p ^ 2 * q ^ 2) := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hpq2 : p + 2 ≤ q := by
    rcases hp_odd with ⟨r, rfl⟩
    rcases hq_odd with ⟨s, rfl⟩
    omega
  have h_paq : ¬ IsA388277 (p ^ a * q) := non3_biprime_pa_q hp hq hp5 hpq ha
  have h_p2q2 : ¬ IsA388277 (p ^ 2 * q ^ 2) := non3_biprime_p2_q2 hp hq hp5 hpq
  have h_p2qb : ¬ IsA388277 (p ^ 2 * q ^ b) := by
    rcases eq_or_lt_of_le hb with rfl | hb2
    · simpa only [pow_one] using non3_biprime_pa_q hp hq hp5 hpq (by norm_num)
    · rcases eq_or_lt_of_le (show 2 ≤ b by omega) with rfl | hb3
      · exact h_p2q2
      · intro hk
        have hbase := non3_biprime_base hp hq hp5 hpq (by norm_num) hb hk
        set sp := divisorSum (p ^ 2)
        set sq := divisorSum (q ^ b)
        have hsp_val : sp = p ^ 2 + p + 1 := by
          dsimp [sp]; rw [divisorSum_prime_pow hp]
          simp [Finset.sum_range_succ]; ring
        have hsq_gt : q ^ b < sq := pow_lt_divisorSum_prime_pow hq hb
        have hg2 : Nat.gcd 2 (sp * sq) ≤ 2 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 2 _)
        have hgp : Nat.gcd (p ^ 2) sq ≤ p ^ 2 :=
          Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_left _ _)
        have hmain : sp * sq ≤ 4 * (b + 1) * p ^ 2 * Nat.gcd (q ^ b) sp := by
          have hm := Nat.mul_le_mul_right (Nat.gcd (q ^ b) sp)
            (Nat.mul_le_mul (Nat.mul_le_mul_left (2 * (2 + 1) * (b + 1)) hg2) hgp)
          linarith
        have hsp_lt_q2 : sp < q ^ 2 := by nlinarith
        have hgq_cases : Nat.gcd (q ^ b) sp = 1 ∨ Nat.gcd (q ^ b) sp = q := by
          rcases (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_left (q ^ b) sp) with ⟨s, hs, heq⟩
          rcases s with _ | _ | s'
          · left; simpa using heq
          · right; simpa using heq
          · exfalso
            have hq2 : q ^ 2 ≤ q ^ (s' + 2) := Nat.pow_le_pow_right hq.pos (by omega)
            have : q ^ (s' + 2) ≤ sp := Nat.le_of_dvd (by omega) (heq ▸ Nat.gcd_dvd_right _ _)
            omega
        rcases hgq_cases with hgq1 | hgqq
        · rw [hgq1, mul_one] at hmain
          have hsq_le : sq < 4 * (b + 1) := by nlinarith
          have h7b : 7 ^ b < 4 * (b + 1) :=
            lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) b) (lt_trans hsq_gt hsq_le)
          have hbig : ∀ t : ℕ, 3 ≤ t → 4 * (t + 1) ≤ 7 ^ t := by
            intro t ht
            induction t, ht using Nat.le_induction with
            | base => norm_num
            | succ m hm ih => have : 7 ^ (m + 1) = 7 * 7 ^ m := pow_succ' 7 m; omega
          have := hbig b hb3
          omega
        · rw [hgqq] at hmain
          have h1 : p ^ 2 * (q * q ^ (b - 1)) < 4 * (b + 1) * p ^ 2 * q := by
            have hsplit : q ^ b = q * q ^ (b - 1) := by rw [← pow_succ']; congr 1; omega
            rw [← hsplit]
            have : p ^ 2 * q ^ b < sp * sq := Nat.mul_lt_mul'' (by omega) hsq_gt
            linarith
          have h2 : q ^ (b - 1) < 4 * (b + 1) := by
            have : (p ^ 2 * q) * q ^ (b - 1) < (p ^ 2 * q) * (4 * (b + 1)) := by linarith
            exact Nat.lt_of_mul_lt_mul_left this
          have h7 : 7 ^ (b - 1) < 4 * (b + 1) :=
            lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) (b - 1)) h2
          have hbig : ∀ t : ℕ, 3 ≤ t → 4 * (t + 1) ≤ 7 ^ (t - 1) := by
            intro t ht
            induction t, ht using Nat.le_induction with
            | base => norm_num
            | succ m hm ih =>
              have h7m : 7 ^ m = 7 * 7 ^ (m - 1) := by
                cases m with
                | zero => omega
                | succ r => simp [pow_succ']
              calc 4 * (m + 2) ≤ 7 * (4 * (m + 1)) := by omega
                _ ≤ 7 * 7 ^ (m - 1) := Nat.mul_le_mul_left 7 ih
                _ = 7 ^ m := h7m.symm
          have := hbig b hb3
          omega
  exact ⟨non3_biprime_p_qb hp hq hp5 hpq hb, h_paq, h_p2qb, h_p2q2⟩

/-! ### Section 6: Effective `S`-unit finiteness and infinitude of prime supports -/

private lemma pow_two_dominates_poly (d C : ℕ) :
    ∃ E₀ : ℕ, ∀ E : ℕ, E₀ ≤ E → C * (E + 1) ^ d < 2 ^ E := by
  have hfact : (d + 1).factorial * (C + 1) * 2 ^ (d + 1) > 0 := by positivity
  set M := max (2 * (d + 1)) ((d + 1).factorial * (C + 1) * 2 ^ (d + 1) + 2 * (d + 1))
  refine ⟨M, fun E hE => ?_⟩
  have hE2 : 2 * (d + 1) ≤ E := le_trans (le_max_left _ _) hE
  have hchoose_le : Nat.choose E (d + 1) ≤ 2 ^ E := by
    have hsum : ∑ k ∈ Finset.range (E + 1), Nat.choose E k = 2 ^ E := Nat.sum_range_choose E
    rw [← hsum]
    exact Finset.single_le_sum (f := fun k => Nat.choose E k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hdesc : (E - d) ^ (d + 1) ≤ Nat.descFactorial E (d + 1) := by
    have hgen : ∀ k : ℕ, k ≤ E + 1 → (E + 1 - k) ^ k ≤ Nat.descFactorial E k := by
      intro k hk
      induction k with
      | zero => simp
      | succ j ih =>
        rw [Nat.descFactorial_succ, pow_succ]
        have h1 : (E + 1 - (j + 1)) ^ j ≤ (E + 1 - j) ^ j :=
          Nat.pow_le_pow_left (by omega) j
        have h2 := le_trans h1 (ih (by omega))
        have h3 : E + 1 - (j + 1) = E - j := by omega
        rw [h3, mul_comm (E - j)]
        exact Nat.mul_le_mul_right (E - j) (by rwa [← h3])
    simpa [show E + 1 - (d + 1) = E - d by omega] using hgen (d + 1) (by omega)
  have h2Ed : E + 1 ≤ 2 * (E - d) := by omega
  have hpow_le : (E + 1) ^ (d + 1) ≤ 2 ^ (d + 1) * Nat.descFactorial E (d + 1) := by
    calc (E + 1) ^ (d + 1) ≤ (2 * (E - d)) ^ (d + 1) := Nat.pow_le_pow_left h2Ed (d + 1)
      _ = 2 ^ (d + 1) * (E - d) ^ (d + 1) := mul_pow 2 (E - d) (d + 1)
      _ ≤ 2 ^ (d + 1) * Nat.descFactorial E (d + 1) := Nat.mul_le_mul_left _ hdesc
  have hcd : Nat.descFactorial E (d + 1) = (d + 1).factorial * Nat.choose E (d + 1) := by
    rw [Nat.choose_eq_descFactorial_div_factorial,
      Nat.mul_div_cancel' (Nat.factorial_dvd_descFactorial E (d + 1))]
  have hbig : (d + 1).factorial * (C + 1) * 2 ^ (d + 1) < E + 1 := by
    have : (d + 1).factorial * (C + 1) * 2 ^ (d + 1) + 2 * (d + 1) ≤ E :=
      le_trans (le_max_right _ _) hE
    omega
  have hmain : (d + 1).factorial * 2 ^ (d + 1) * (C * (E + 1) ^ d) <
      (d + 1).factorial * 2 ^ (d + 1) * Nat.choose E (d + 1) := by
    calc (d + 1).factorial * 2 ^ (d + 1) * (C * (E + 1) ^ d)
        < (d + 1).factorial * (C + 1) * 2 ^ (d + 1) * (E + 1) ^ d := by
          have : 0 < (d + 1).factorial * 2 ^ (d + 1) * (E + 1) ^ d := by positivity
          nlinarith
      _ < (E + 1) * (E + 1) ^ d :=
          Nat.mul_lt_mul_of_pos_right hbig (by positivity)
      _ = (E + 1) ^ (d + 1) := (pow_succ' (E + 1) d).symm
      _ ≤ 2 ^ (d + 1) * ((d + 1).factorial * Nat.choose E (d + 1)) := by rwa [hcd] at hpow_le
      _ = (d + 1).factorial * 2 ^ (d + 1) * Nat.choose E (d + 1) := by ring
  exact lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_left hmain) hchoose_le

/-- Effective `S`-unit finiteness for abundancy-numerator dominance and for OEIS A388277: for every
finite set `S` of natural numbers, both `{n : ℕ | IsAbundancyDom n ∧ n.primeFactors ⊆ S}` and
`{k : ℕ | IsA388277 k ∧ k.primeFactors ⊆ S}` are finite. Consequently, every infinite subset of
OEIS A388277 has infinitely many distinct prime divisors across its elements. -/
theorem abundancyDom_and_a388277_s_unit_finite :
    (∀ S : Finset ℕ, {n : ℕ | IsAbundancyDom n ∧ n.primeFactors ⊆ S}.Finite) ∧
    (∀ S : Finset ℕ, {k : ℕ | IsA388277 k ∧ k.primeFactors ⊆ S}.Finite) ∧
    (∀ T : Set ℕ, T.Infinite → (∀ k ∈ T, IsA388277 k) →
      {p : ℕ | p.Prime ∧ ∃ k ∈ T, p ∣ k}.Infinite) := by
  have hsunit : ∀ S : Finset ℕ, {n : ℕ | IsAbundancyDom n ∧ n.primeFactors ⊆ S}.Finite := by
    intro S
    set P := S.filter Nat.Prime
    set C_P : ℕ := ∏ q ∈ P, ∏ p ∈ P.erase q, max (p + 1) (p ^ (q - 1))
    obtain ⟨E₀, hE₀⟩ := pow_two_dominates_poly (P.card * P.card) C_P
    set E_max := max E₀ 1
    set B := ∏ p ∈ P, p ^ E_max
    refine (Set.finite_le_nat B).subset ?_
    rintro n ⟨hn, hsub⟩
    have hn1 : 1 ≤ n := hn.1
    have hn0 : n ≠ 0 := by omega
    have hsubP : n.primeFactors ⊆ P := fun p hp =>
      Finset.mem_filter.mpr ⟨hsub hp, Nat.prime_of_mem_primeFactors hp⟩
    have hall_le : ∀ p ∈ n.primeFactors, n.factorization p ≤ E_max := by
      by_contra hnot
      have hex : ∃ p₀ ∈ n.primeFactors, E_max < n.factorization p₀ := by
        by_contra hall
        apply hnot
        intro p hp
        by_contra hgt
        exact hall ⟨p, hp, by omega⟩
      have hmax_ne : n.primeFactors.Nonempty := by
        rcases hex with ⟨p₀, hp₀, _⟩
        exact ⟨p₀, hp₀⟩
      set E := (n.primeFactors.image n.factorization).max' (hmax_ne.image _)
      have hE_ge : ∀ p ∈ n.primeFactors, n.factorization p ≤ E := fun p hp =>
        Finset.le_max' _ _ (Finset.mem_image_of_mem n.factorization hp)
      have hE_att : ∃ p0 ∈ n.primeFactors, n.factorization p0 = E := by
        have hmem := Finset.max'_mem (n.primeFactors.image n.factorization) (hmax_ne.image _)
        exact Finset.mem_image.mp hmem
      have hE_gt : E₀ ≤ E := by
        rcases hex with ⟨p₀, hp₀, hgt⟩
        have := hE_ge p₀ hp₀
        omega
      rcases hE_att with ⟨pstar, hpstar_mem, hpstar_eq⟩
      have hpstar : pstar.Prime := Nat.prime_of_mem_primeFactors hpstar_mem
      have h2E_le_n : 2 ^ E ≤ n := by
        calc 2 ^ E ≤ pstar ^ E := Nat.pow_le_pow_left hpstar.two_le E
          _ = pstar ^ n.factorization pstar := by rw [hpstar_eq]
          _ ≤ n := Nat.le_of_dvd hn1 (Nat.ordProj_dvd n pstar)
      have htau_le : divisorCount n ≤ (E + 1) ^ P.card := by
        rw [divisorCount_prod_primeFactors hn0]
        calc ∏ p ∈ n.primeFactors, (n.factorization p + 1)
            ≤ ∏ _p ∈ n.primeFactors, (E + 1) :=
              Finset.prod_le_prod' fun p hp => by have := hE_ge p hp; omega
          _ = (E + 1) ^ n.primeFactors.card := by simp
          _ ≤ (E + 1) ^ P.card :=
              Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsubP)
      have hgcd_le : Nat.gcd n (divisorSum n) ≤
          C_P * (E + 1) ^ (P.card * (P.card - 1)) := by
        set g := Nat.gcd n (divisorSum n)
        have hg0 : g ≠ 0 := (gcd_divisorSum_pos hn1).ne'
        have hgsub : g.primeFactors ⊆ n.primeFactors :=
          Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) hn0
        have hg_eq : g = ∏ q ∈ g.primeFactors, q ^ g.factorization q := by
          conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hg0, Finsupp.prod,
            Nat.support_factorization]
        have hq_bound : ∀ q ∈ P, q ^ g.factorization q ≤
            (∏ p ∈ P.erase q, max (p + 1) (p ^ (q - 1))) * (E + 1) ^ (P.card - 1) := by
          intro q hqP
          have hq : q.Prime := (Finset.mem_filter.mp hqP).2
          have hgq_le : g.factorization q ≤ (divisorSum n).factorization q := by
            rw [Nat.factorization_gcd hn0 (divisorSum_pos hn1).ne', Finsupp.inf_apply]
            exact min_le_right _ _
          have hsum_fac : (divisorSum n).factorization q =
              ∑ p ∈ n.primeFactors.erase q,
                (divisorSum (p ^ n.factorization p)).factorization q := by
            rw [divisorSum_prod_primeFactors hn0]
            have hprod_fac : ∀ T : Finset ℕ,
                (∏ p ∈ T, divisorSum (p ^ n.factorization p)).factorization q =
                  ∑ p ∈ T, (divisorSum (p ^ n.factorization p)).factorization q := by
              intro T
              induction T using Finset.cons_induction with
              | empty => simp
              | cons p t hpt ih =>
                have hp_ne : divisorSum (p ^ n.factorization p) ≠ 0 := by
                  rcases Nat.eq_zero_or_pos p with rfl | hpp
                  · rw [Nat.factorization_zero_right, pow_zero, divisorSum_one]; norm_num
                  · exact (divisorSum_pos (Nat.one_le_pow _ _ hpp)).ne'
                have ht_ne : (∏ r ∈ t, divisorSum (r ^ n.factorization r)) ≠ 0 := by
                  refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
                  rcases Nat.eq_zero_or_pos r with rfl | hrp
                  · rw [Nat.factorization_zero_right, pow_zero, divisorSum_one]; norm_num
                  · exact (divisorSum_pos (Nat.one_le_pow _ _ hrp)).ne'
                rw [Finset.prod_cons, Nat.factorization_mul hp_ne ht_ne, Finsupp.add_apply,
                  Finset.sum_cons, ih]
            rw [hprod_fac]
            by_cases hqm : q ∈ n.primeFactors
            · rw [← Finset.add_sum_erase _ _ hqm]
              have hself : (divisorSum (q ^ n.factorization q)).factorization q = 0 :=
                Nat.factorization_eq_zero_of_not_dvd
                  (hq.coprime_iff_not_dvd.mp (coprime_prime_divisorSum_prime_pow hq))
              rw [hself, zero_add]
            · rw [Finset.erase_eq_of_notMem hqm]
          have herase_sub : n.primeFactors.erase q ⊆ P.erase q :=
            Finset.erase_subset_erase q hsubP
          have hcard_er : (P.erase q).card = P.card - 1 := Finset.card_erase_of_mem hqP
          calc q ^ g.factorization q
              ≤ q ^ (divisorSum n).factorization q := Nat.pow_le_pow_right hq.pos hgq_le
            _ = ∏ p ∈ n.primeFactors.erase q,
                  q ^ (divisorSum (p ^ n.factorization p)).factorization q := by
                rw [hsum_fac, Finset.prod_pow_eq_pow_sum]
            _ ≤ ∏ p ∈ n.primeFactors.erase q,
                  (max (p + 1) (p ^ (q - 1)) * (E + 1)) := by
                refine Finset.prod_le_prod' fun p hp => ?_
                have hne : p ≠ q := (Finset.mem_erase.mp hp).1
                have hpm : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
                have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
                exact le_trans
                  (divisorSum_prime_pow_factorization_bound p q (n.factorization p) hpp hq hne)
                  (Nat.mul_le_mul_left _ (by have := hE_ge p hpm; omega))
            _ ≤ ∏ p ∈ P.erase q, (max (p + 1) (p ^ (q - 1)) * (E + 1)) := by
                refine Finset.prod_le_prod_of_subset_of_one_le' herase_sub fun p hp _ => ?_
                have hpp : p.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
                have h1 : 1 ≤ max (p + 1) (p ^ (q - 1)) :=
                  le_trans (by have := hpp.pos; omega) (le_max_left _ _)
                exact Nat.mul_pos h1 (by omega)
            _ = (∏ p ∈ P.erase q, max (p + 1) (p ^ (q - 1))) * (E + 1) ^ (P.card - 1) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_er]
        calc g = ∏ q ∈ g.primeFactors, q ^ g.factorization q := hg_eq
          _ ≤ ∏ q ∈ P, q ^ g.factorization q :=
              Finset.prod_le_prod_of_subset_of_one_le' (Finset.Subset.trans hgsub hsubP)
                fun q hq _ => Nat.one_le_pow _ _ (Finset.mem_filter.mp hq).2.pos
          _ ≤ ∏ q ∈ P,
                ((∏ p ∈ P.erase q, max (p + 1) (p ^ (q - 1))) * (E + 1) ^ (P.card - 1)) :=
              Finset.prod_le_prod' fun q hq => hq_bound q hq
          _ = C_P * (E + 1) ^ (P.card * (P.card - 1)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, mul_comm (P.card - 1)]
      have hdom := (isAbundancyDom_iff.mp hn).2
      have hcomb : 2 ^ E ≤ C_P * (E + 1) ^ (P.card * P.card) := by
        calc 2 ^ E ≤ n := h2E_le_n
          _ ≤ divisorSum n := self_le_divisorSum hn1
          _ ≤ divisorCount n * Nat.gcd n (divisorSum n) := hdom
          _ ≤ (E + 1) ^ P.card * (C_P * (E + 1) ^ (P.card * (P.card - 1))) :=
              Nat.mul_le_mul htau_le hgcd_le
          _ = C_P * (E + 1) ^ (P.card + P.card * (P.card - 1)) := by
              rw [pow_add]; ring
          _ ≤ C_P * (E + 1) ^ (P.card * P.card) := by
              rcases Nat.eq_zero_or_pos P.card with hc0 | hcp
              · simp [hc0]
              · have heq : P.card + P.card * (P.card - 1) = P.card * P.card := by
                  cases P.card with
                  | zero => omega
                  | succ m => simp only [Nat.add_sub_cancel]; ring
                rw [heq]
      exact not_lt_of_ge hcomb (hE₀ E hE_gt)
    calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0, Finsupp.prod,
            Nat.support_factorization]
      _ ≤ ∏ p ∈ n.primeFactors, p ^ E_max :=
          Finset.prod_le_prod' fun p hp =>
            Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hall_le p hp)
      _ ≤ ∏ p ∈ P, p ^ E_max :=
          Finset.prod_le_prod_of_subset_of_one_le' hsubP fun p hp _ =>
            Nat.one_le_pow _ _ (Finset.mem_filter.mp hp).2.pos
  have ha388 : ∀ S : Finset ℕ, {k : ℕ | IsA388277 k ∧ k.primeFactors ⊆ S}.Finite := by
    intro S
    have hfin := hsunit (insert 2 S)
    have himg : (fun k : ℕ => 2 * k) '' {k : ℕ | IsA388277 k ∧ k.primeFactors ⊆ S} ⊆
        {n : ℕ | IsAbundancyDom n ∧ n.primeFactors ⊆ insert 2 S} := by
      rintro _ ⟨k, ⟨hk, hsub⟩, rfl⟩
      refine ⟨(abundancyNum_rat_and_a388277_iff.2.2 k).mp hk |>.2, ?_⟩
      intro p hp
      have hk0 : k ≠ 0 := Nat.ne_of_gt (odd_pos hk.1)
      rcases (Nat.prime_of_mem_primeFactors hp).dvd_mul.mp
          (Nat.dvd_of_mem_primeFactors hp) with h2 | hkd
      · have hp2 : p = 2 :=
          (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) Nat.prime_two).mp h2
        exact hp2 ▸ Finset.mem_insert_self 2 S
      · exact Finset.mem_insert_of_mem
          (hsub (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hkd, hk0⟩))
    exact Set.Finite.of_finite_image (hfin.subset himg)
      (fun a _ b _ hab => by omega)
  refine ⟨hsunit, ha388, fun T hTinf hTsub => ?_⟩
  intro hfin
  set S := hfin.toFinset
  have hT_sub_S : T ⊆ {k : ℕ | IsA388277 k ∧ k.primeFactors ⊆ S} := by
    intro k hkT
    refine ⟨hTsub k hkT, fun p hp => hfin.mem_toFinset.mpr ?_⟩
    exact ⟨Nat.prime_of_mem_primeFactors hp, k, hkT, Nat.dvd_of_mem_primeFactors hp⟩
  exact hTinf ((ha388 S).subset hT_sub_S)

/-! ### Section 7: Exact doubling transfer theorem for odd abundancy-dominated integers -/

private lemma abundancyNum_two_mul_odd_cases {k : ℕ} (hk : Odd k) :
    (¬ IsSquare k ∧ (divisorSum k).factorization 3 < k.factorization 3 →
      2 * abundancyNum (2 * k) = abundancyNum k) ∧
    (¬ IsSquare k ∧ k.factorization 3 ≤ (divisorSum k).factorization 3 →
      2 * abundancyNum (2 * k) = 3 * abundancyNum k) ∧
    (IsSquare k ∧ (divisorSum k).factorization 3 < k.factorization 3 →
      abundancyNum (2 * k) = abundancyNum k) ∧
    (IsSquare k ∧ k.factorization 3 ≤ (divisorSum k).factorization 3 →
      abundancyNum (2 * k) = 3 * abundancyNum k) := by
  have hk1 : 1 ≤ k := odd_pos hk
  have hk0 : k ≠ 0 := by omega
  have hs0 : divisorSum k ≠ 0 := (divisorSum_pos hk1).ne'
  have h2k1 : 1 ≤ 2 * k := by omega
  have hk2 : k.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    rcases hk with ⟨r, rfl⟩; omega)
  have h3p : Nat.Prime 3 := by norm_num
  have hfac_gen : ∀ q : ℕ,
      (abundancyNum (2 * k)).factorization q =
        (if q = 2 then (divisorSum k).factorization 2 - 1
         else if q = 3 then ((divisorSum k).factorization 3 + 1) - k.factorization 3
         else (divisorSum k).factorization q - k.factorization q) := by
    intro q
    rw [factorization_abundancyNum h2k1, divisorSum_two_mul_odd hk,
      Nat.factorization_mul (by norm_num) hs0, Nat.factorization_mul (by norm_num) hk0,
      Finsupp.add_apply, Finsupp.add_apply]
    split_ifs with hq2 hq3
    · subst hq2
      simp [hk2, Nat.prime_two.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by norm_num)]
    · subst hq3
      simp [h3p.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by norm_num)]
      omega
    · have h2q : (2 : ℕ).factorization q = 0 := by
        by_cases hqp : q.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
            hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hd))
        · exact Nat.factorization_eq_zero_of_not_prime 2 hqp
      have h3q : (3 : ℕ).factorization q = 0 := by
        by_cases hqp : q.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
            hq3 ((Nat.prime_dvd_prime_iff_eq hqp h3p).mp hd))
        · exact Nat.factorization_eq_zero_of_not_prime 3 hqp
      simp [h2q, h3q]
  have hnsq_v2 : ¬ IsSquare k → 1 ≤ (divisorSum k).factorization 2 := fun hnsq => by
    have hnodd : ¬ Odd (divisorSum k) := fun ho => hnsq ((divisorSum_odd_iff_isSquare hk).mp ho)
    have h2d : 2 ∣ divisorSum k := by rw [Nat.odd_iff] at hnodd; omega
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two hs0 h2d
  have hsq_v2 : IsSquare k → (divisorSum k).factorization 2 = 0 := fun hsq => by
    have ho : Odd (divisorSum k) := (divisorSum_odd_iff_isSquare hk).mpr hsq
    exact Nat.factorization_eq_zero_of_not_dvd (by rcases ho with ⟨r, hr⟩; omega)
  have hne2 : abundancyNum (2 * k) ≠ 0 := (abundancyNum_pos h2k1).ne'
  have hne1 : abundancyNum k ≠ 0 := (abundancyNum_pos hk1).ne'
  refine ⟨fun ⟨hnsq, hlt⟩ => ?_, fun ⟨hnsq, hle⟩ => ?_,
    fun ⟨hsq, hlt⟩ => ?_, fun ⟨hsq, hle⟩ => ?_⟩
  · apply Nat.eq_of_factorization_eq (mul_ne_zero (by norm_num) hne2) hne1
    intro q
    have hv2 := hnsq_v2 hnsq
    rw [Nat.factorization_mul (by norm_num) hne2, Finsupp.add_apply, hfac_gen q,
      factorization_abundancyNum hk1]
    split_ifs with hq2 hq3
    · subst hq2; simp [hk2, Nat.prime_two.factorization_self]; omega
    · subst hq3
      simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by norm_num)]
      omega
    · have h2q : (2 : ℕ).factorization q = 0 := by
        by_cases hqp : q.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hd)
        · exact Nat.factorization_eq_zero_of_not_prime 2 hqp
      simp [h2q]
  · apply Nat.eq_of_factorization_eq (mul_ne_zero (by norm_num) hne2)
      (mul_ne_zero (by norm_num) hne1)
    intro q
    have hv2 := hnsq_v2 hnsq
    rw [Nat.factorization_mul (by norm_num) hne2, Nat.factorization_mul (by norm_num) hne1,
      Finsupp.add_apply, Finsupp.add_apply, hfac_gen q, factorization_abundancyNum hk1]
    split_ifs with hq2 hq3
    · subst hq2
      simp [hk2, Nat.prime_two.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by norm_num)]
      omega
    · subst hq3
      simp [h3p.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by norm_num)]
      omega
    · have h2q : (2 : ℕ).factorization q = 0 := by
        by_cases hqp : q.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hd)
        · exact Nat.factorization_eq_zero_of_not_prime 2 hqp
      have h3q : (3 : ℕ).factorization q = 0 := by
        by_cases hqp : q.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hq3 ((Nat.prime_dvd_prime_iff_eq hqp h3p).mp hd)
        · exact Nat.factorization_eq_zero_of_not_prime 3 hqp
      simp [h2q, h3q]
  · apply Nat.eq_of_factorization_eq hne2 hne1
    intro q
    have hv2 := hsq_v2 hsq
    rw [hfac_gen q, factorization_abundancyNum hk1]
    split_ifs with hq2 hq3
    · subst hq2; simp [hv2, hk2]
    · subst hq3; omega
    · rfl
  · apply Nat.eq_of_factorization_eq hne2 (mul_ne_zero (by norm_num) hne1)
    intro q
    have hv2 := hsq_v2 hsq
    rw [Nat.factorization_mul (by norm_num) hne1, Finsupp.add_apply, hfac_gen q,
      factorization_abundancyNum hk1]
    split_ifs with hq2 hq3
    · subst hq2
      simp [hv2, hk2, Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by norm_num)]
    · subst hq3; simp [h3p.factorization_self]; omega
    · have h3q : (3 : ℕ).factorization q = 0 := by
        by_cases hqp : q.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hq3 ((Nat.prime_dvd_prime_iff_eq hqp h3p).mp hd)
        · exact Nat.factorization_eq_zero_of_not_prime 3 hqp
      simp [h3q]

/-- Exact doubling transfer theorem for odd integers satisfying `num(σ(k) / k) ≤ τ(k)` (addressing
the companion subsequence question recorded on OEIS A388277): every non-square odd `k` with
`IsAbundancyDom k` belongs to OEIS A388277 with `4 * num(σ(2k) / (2k)) ≤ 3 * τ(2k)`, every odd `k`
with `IsAbundancyDom k` and `v_3(σ(k)) < v_3(k)` belongs to OEIS A388277 with
`2 * num(σ(2k) / (2k)) ≤ τ(2k)`, and `k ∉ A388277` holds if and only if `k` is an odd square with
`v_3(k) ≤ v_3(σ(k))` and `2 * τ(k) < 3 * num(σ(k) / k)`. -/
theorem odd_abundancyDom_doubling_transfer (k : ℕ) (hk : Odd k) (hdom : IsAbundancyDom k) :
    (¬ IsSquare k →
      IsA388277 k ∧ 4 * abundancyNum (2 * k) ≤ 3 * divisorCount (2 * k)) ∧
    ((divisorSum k).factorization 3 < k.factorization 3 →
      IsA388277 k ∧ 2 * abundancyNum (2 * k) ≤ divisorCount (2 * k)) ∧
    (¬ IsA388277 k ↔
      IsSquare k ∧ k.factorization 3 ≤ (divisorSum k).factorization 3 ∧
        2 * divisorCount k < 3 * abundancyNum k) := by
  have hcases := abundancyNum_two_mul_odd_cases hk
  have htc := divisorCount_two_mul_odd hk
  have hle : abundancyNum k ≤ divisorCount k := hdom.2
  have hnsq : ¬ IsSquare k →
      IsA388277 k ∧ 4 * abundancyNum (2 * k) ≤ 3 * divisorCount (2 * k) := by
    intro hn
    by_cases h3 : (divisorSum k).factorization 3 < k.factorization 3
    · have heq := hcases.1 ⟨hn, h3⟩
      exact ⟨⟨hk, by omega⟩, by omega⟩
    · have heq := hcases.2.1 ⟨hn, by omega⟩
      exact ⟨⟨hk, by omega⟩, by omega⟩
  have hv3 : (divisorSum k).factorization 3 < k.factorization 3 →
      IsA388277 k ∧ 2 * abundancyNum (2 * k) ≤ divisorCount (2 * k) := by
    intro h3
    by_cases hsq : IsSquare k
    · have heq := hcases.2.2.1 ⟨hsq, h3⟩
      exact ⟨⟨hk, by omega⟩, by omega⟩
    · have heq := hcases.1 ⟨hsq, h3⟩
      exact ⟨⟨hk, by omega⟩, by omega⟩
  refine ⟨hnsq, hv3, ?_⟩
  constructor
  · intro hnot
    have hsq : IsSquare k := by
      by_contra hn
      exact hnot (hnsq hn).1
    have h3le : k.factorization 3 ≤ (divisorSum k).factorization 3 := by
      by_contra hlt
      exact hnot (hv3 (by omega)).1
    have heq := hcases.2.2.2 ⟨hsq, h3le⟩
    refine ⟨hsq, h3le, ?_⟩
    by_contra hge
    exact hnot ⟨hk, by omega⟩
  · rintro ⟨hsq, h3le, hlt⟩ hmem
    have heq := hcases.2.2.2 ⟨hsq, h3le⟩
    have := hmem.2
    omega

/-! ### Section 8: Quantitative upper bound `O(X / log log X)` and asymptotic density zero -/

private lemma prime_succ_dvd_abundancyNum_mul_gcd {m p : ℕ}
    (hm : 1 ≤ m) (hp : p.Prime) (hnd : ¬ p ∣ m) :
    p + 1 ∣ abundancyNum (m * p) * Nat.gcd m (p + 1) := by
  have hcop : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr hnd).symm
  have hsum : divisorSum (m * p) = divisorSum m * (p + 1) := by
    rw [divisorSum_mul_of_coprime hcop, divisorSum_prime hp]
  set g := Nat.gcd (m * p) (divisorSum (m * p))
  have hnum : abundancyNum (m * p) * g = divisorSum m * (p + 1) := by
    rw [← hsum]
    exact abundancyNum_mul_gcd (m * p)
  have hcop_pp1 : Nat.Coprime p (p + 1) := by simp
  have hgcd_p1 : Nat.gcd (m * p) (p + 1) = Nat.gcd m (p + 1) := by
    rw [mul_comm m p]
    exact coprime_gcd_mul_left hcop_pp1
  have hg_dvd : g ∣ divisorSum m * Nat.gcd m (p + 1) := by
    rw [← hgcd_p1, ← Nat.gcd_mul_left]
    refine Nat.dvd_gcd ?_ ?_
    · exact dvd_trans (Nat.gcd_dvd_left _ _) (dvd_mul_left (m * p) (divisorSum m))
    · rw [← hsum]
      exact Nat.gcd_dvd_right _ _
  rcases hg_dvd with ⟨t, ht⟩
  have hsm_pos : 0 < divisorSum m := divisorSum_pos hm
  have hmul_eq : divisorSum m * (abundancyNum (m * p) * Nat.gcd m (p + 1)) =
      divisorSum m * ((p + 1) * t) := by
    have h1 : abundancyNum (m * p) * g * t = divisorSum m * (p + 1) * t :=
      congrArg (· * t) hnum
    have h2 : abundancyNum (m * p) * (g * t) =
        abundancyNum (m * p) * (divisorSum m * Nat.gcd m (p + 1)) := by
      rw [← ht]
    linarith
  exact ⟨t, Nat.eq_of_mul_eq_mul_left hsm_pos hmul_eq⟩

private lemma harmonic_ge_log (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N : ℝ) ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
  have htel : ∀ n : ℕ, 1 ≤ n →
      Real.log ((n : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at h2 ⊢; exact h2
    | succ r hr ihr =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have hinc : Real.log ((r : ℝ) + 2) - Real.log ((r : ℝ) + 1) ≤ 1 / ((r : ℝ) + 1) := by
        have hpos2 : (0 : ℝ) < ((r : ℝ) + 2) / ((r : ℝ) + 1) := by positivity
        have hsub := Real.log_le_sub_one_of_pos hpos2
        have hd : ((r : ℝ) + 2) / ((r : ℝ) + 1) - 1 = 1 / ((r : ℝ) + 1) := by field_simp; ring
        rw [Real.log_div (by positivity) hr1.ne', hd] at hsub
        exact hsub
      push_cast
      have hcast2 : (r : ℝ) + 1 + 1 = (r : ℝ) + 2 := by ring
      rw [hcast2]
      linarith
  exact le_trans (Real.log_le_log (by positivity) (by linarith)) (htel N hN)

private lemma harmonic_le_log_add_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep : 1 / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
      have hsub : Real.log ((m : ℝ) / ((m : ℝ) + 1)) ≤ (m : ℝ) / ((m : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hmpos.ne' hm1pos.ne'] at hsub
      have halg : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by field_simp; ring
      linarith
    push_cast
    linarith

private lemma sum_inv_sq_tail (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc (a + 1) b, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  by_cases hab : a + 1 ≤ b
  · have hle : ∀ k ∈ Finset.Icc (a + 1) b,
        (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      have hkp : (0 : ℝ) < (k : ℝ) := by positivity
      have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
        field_simp; ring
      rw [hdiff, one_div_le_one_div (by positivity) (by positivity)]
      nlinarith
    have htel : ∀ n : ℕ, a ≤ n →
        ∑ k ∈ Finset.Icc (a + 1) n, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
          1 / (a : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast
        ring
    calc ∑ k ∈ Finset.Icc (a + 1) b, (1 : ℝ) / ((k : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.Icc (a + 1) b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
          Finset.sum_le_sum hle
      _ = 1 / (a : ℝ) - 1 / (b : ℝ) := htel b (by omega)
      _ ≤ 1 / (a : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
          linarith
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]
    positivity

private lemma sum_primes_inv_sq_le_one (N : ℕ) :
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 := by
  have hsub : (Finset.range (N + 1)).filter Nat.Prime ⊆ Finset.Icc 2 (max N 2) := by
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_range.mp h1.1
    have h3 := h1.2.two_le
    exact Finset.mem_Icc.mpr ⟨h3, by omega⟩
  calc ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.Icc 2 (max N 2), (1 : ℝ) / ((k : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 1 / ((1 : ℕ) : ℝ) := sum_inv_sq_tail 1 (max N 2) le_rfl
    _ = 1 := by norm_num

private lemma mertens_lower (N : ℕ) (hN : 2 ≤ N) :
    Real.log (Real.log (N : ℝ)) - 2 ≤
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  set P := (Finset.range (N + 1)).filter Nat.Prime
  have heuler : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤
      ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    have hgeom : ∀ p ∈ P,
        ∑ j ∈ Finset.range (N + 1), (1 : ℝ) / ((p : ℝ) ^ j) ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have hx0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      have hx1 : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have hid : (1 - (1 : ℝ) / (p : ℝ)) *
          (∑ j ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ j) =
          1 - ((1 : ℝ) / (p : ℝ)) ^ (N + 1) := by
        rw [mul_comm, geom_sum_mul_neg]
      have hle1 : (1 - (1 : ℝ) / (p : ℝ)) *
          (∑ j ∈ Finset.range (N + 1), (1 : ℝ) / ((p : ℝ) ^ j)) ≤ 1 := by
        have hsame : ∑ j ∈ Finset.range (N + 1), (1 : ℝ) / ((p : ℝ) ^ j) =
            ∑ j ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ j :=
          Finset.sum_congr rfl fun j _ => by rw [one_div_pow]
        rw [hsame, hid]
        have : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (N + 1) := pow_nonneg hx0 _
        linarith
      have hpos : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by linarith
      calc ∑ j ∈ Finset.range (N + 1), (1 : ℝ) / ((p : ℝ) ^ j)
          = (1 - (1 : ℝ) / (p : ℝ))⁻¹ *
              ((1 - (1 : ℝ) / (p : ℝ)) *
                ∑ j ∈ Finset.range (N + 1), (1 : ℝ) / ((p : ℝ) ^ j)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        _ ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hpos.le)
        _ = (1 - (1 : ℝ) / (p : ℝ))⁻¹ := mul_one _
    have hsmooth : ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ Q), (1 : ℝ) / (n : ℝ) ≤
          ∏ p ∈ Q, ∑ j ∈ Finset.range (N + 1), (1 : ℝ) / ((p : ℝ) ^ j) := by
      intro Q hQ
      induction Q using Finset.cons_induction with
      | empty =>
        have h1 : (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ ∅) = {1} := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty,
            Nat.primeFactors_eq_empty, Finset.mem_singleton]
          omega
        rw [h1]
        simp
      | cons p t hpt ih =>
        have hp : p.Prime := hQ p (Finset.mem_cons_self p t)
        have ht : ∀ q ∈ t, q.Prime := fun q hq => hQ q (Finset.mem_cons_of_mem hq)
        set St := (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ t)
        set Spt := (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ Finset.cons p t hpt)
        rw [Finset.prod_cons]
        have hdecomp : ∑ n ∈ Spt, (1 : ℝ) / (n : ℝ) ≤
            (∑ j ∈ Finset.range (N + 1), (1 : ℝ) / ((p : ℝ) ^ j)) *
              (∑ m ∈ St, (1 : ℝ) / (m : ℝ)) := by
          rw [Finset.sum_mul]
          conv_rhs =>
            arg 2; ext j
            rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          set f : ℕ → ℕ × ℕ := fun n => (n.factorization p, n / p ^ n.factorization p)
          have hmaps : ∀ n ∈ Spt, f n ∈ Finset.range (N + 1) ×ˢ St := by
            intro n hn
            have hn1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
            have hnN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
            have hsub := (Finset.mem_filter.mp hn).2
            set j := n.factorization p
            set m := n / p ^ j
            have hnm : p ^ j * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
            have hj_lt : j < N + 1 := by
              have h1 : j < 2 ^ j := Nat.lt_two_pow_self
              have h2 : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hp.two_le j
              have h3 : p ^ j ≤ n := Nat.le_of_dvd hn1 (Nat.ordProj_dvd n p)
              omega
            have hm1 : 1 ≤ m := by
              rcases Nat.eq_zero_or_pos m with h0 | hmp
              · rw [h0, mul_zero] at hnm; omega
              · exact hmp
            have hmN : m ≤ N := le_trans (Nat.div_le_self n _) hnN
            have hmp_nd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
            have hmsub : m.primeFactors ⊆ t := by
              intro q hq
              have hqn : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
                ⟨Nat.prime_of_mem_primeFactors hq,
                  dvd_trans (Nat.dvd_of_mem_primeFactors hq) ⟨p ^ j, by rw [← hnm, mul_comm]⟩,
                  by omega⟩
              have hqc := hsub hqn
              rw [Finset.mem_cons] at hqc
              rcases hqc with rfl | hqt
              · exact (hmp_nd (Nat.dvd_of_mem_primeFactors hq)).elim
              · exact hqt
            exact Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr hj_lt,
                Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmN⟩, hmsub⟩⟩
          have hinj : Set.InjOn f Spt := by
            intro a ha b hb hab
            have ha_eq : p ^ a.factorization p * (a / p ^ a.factorization p) = a :=
              Nat.mul_div_cancel' (Nat.ordProj_dvd a p)
            have hb_eq : p ^ b.factorization p * (b / p ^ b.factorization p) = b :=
              Nat.mul_div_cancel' (Nat.ordProj_dvd b p)
            have h1 : a.factorization p = b.factorization p := congrArg Prod.fst hab
            have h2 : a / p ^ a.factorization p = b / p ^ b.factorization p :=
              congrArg Prod.snd hab
            calc a = p ^ a.factorization p * (a / p ^ a.factorization p) := ha_eq.symm
              _ = p ^ b.factorization p * (b / p ^ b.factorization p) := by rw [h2, h1]
              _ = b := hb_eq
          have hval : ∀ n ∈ Spt,
              (1 : ℝ) / (n : ℝ) = (1 : ℝ) / ((p : ℝ) ^ (f n).1) * ((1 : ℝ) / ((f n).2 : ℝ)) := by
            intro n _
            have hnm : n = p ^ (f n).1 * (f n).2 :=
              (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
            have hnr : (n : ℝ) = (p : ℝ) ^ (f n).1 * ((f n).2 : ℝ) := by
              conv_lhs => rw [hnm]
              push_cast; rfl
            rw [hnr, one_div_mul_one_div]
          calc ∑ n ∈ Spt, (1 : ℝ) / (n : ℝ)
              = ∑ n ∈ Spt, (1 : ℝ) / ((p : ℝ) ^ (f n).1) * ((1 : ℝ) / ((f n).2 : ℝ)) :=
                Finset.sum_congr rfl hval
            _ = ∑ x ∈ Spt.image f, (1 : ℝ) / ((p : ℝ) ^ x.1) * ((1 : ℝ) / (x.2 : ℝ)) :=
                (Finset.sum_image (f := fun x : ℕ × ℕ =>
                  (1 : ℝ) / ((p : ℝ) ^ x.1) * ((1 : ℝ) / (x.2 : ℝ))) hinj).symm
            _ ≤ ∑ x ∈ Finset.range (N + 1) ×ˢ St,
                  (1 : ℝ) / ((p : ℝ) ^ x.1) * ((1 : ℝ) / (x.2 : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => by positivity
        refine le_trans hdecomp (mul_le_mul_of_nonneg_left (ih ht) ?_)
        exact Finset.sum_nonneg fun _ _ => by positivity
    have hall : (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ P) = Finset.Icc 1 N := by
      refine Finset.filter_true_of_mem fun n hn => ?_
      intro p hp
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hnN := (Finset.mem_Icc.mp hn).2
      have hple : p ≤ N := le_trans (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)) hnN
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hp⟩
    calc ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)
        ≤ ∏ p ∈ P, ∑ j ∈ Finset.range (N + 1), (1 : ℝ) / ((p : ℝ) ^ j) := by
          rw [← hall]
          exact hsmooth P fun p hp => (Finset.mem_filter.mp hp).2
      _ ≤ ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
          have hpl : ∀ Q : Finset ℕ, Q ⊆ P →
              ∏ p ∈ Q, ∑ j ∈ Finset.range (N + 1), (1 : ℝ) / ((p : ℝ) ^ j) ≤
                ∏ p ∈ Q, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
            intro Q
            refine Finset.cons_induction (by simp) (fun q R hq ih hsub => ?_) Q
            have hqP : q ∈ P := hsub (Finset.mem_cons_self q R)
            have hRP : R ⊆ P := fun x hx => hsub (Finset.mem_cons.mpr (Or.inr hx))
            rw [Finset.prod_cons, Finset.prod_cons]
            have hq0 : (0 : ℝ) ≤ ∑ j ∈ Finset.range (N + 1), (1 : ℝ) / ((q : ℝ) ^ j) :=
              Finset.sum_nonneg fun _ _ => by positivity
            exact mul_le_mul (hgeom q hqP) (ih hRP)
              (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
              (le_trans hq0 (hgeom q hqP))
          exact hpl P Finset.Subset.rfl
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog_le : Real.log (N : ℝ) ≤ ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
    le_trans (harmonic_ge_log N (by omega)) heuler
  have hll : Real.log (Real.log (N : ℝ)) ≤ ∑ p ∈ P, (-Real.log (1 - (1 : ℝ) / (p : ℝ))) := by
    have h1 := Real.log_le_log hlogN_pos hlog_le
    have hpos : ∀ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≠ 0 := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by
        have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      exact inv_ne_zero this.ne'
    rw [Real.log_prod hpos] at h1
    simpa [Real.log_inv] using h1
  have hterm : ∀ p ∈ P,
      -Real.log (1 - (1 : ℝ) / (p : ℝ)) ≤
        (1 : ℝ) / (p : ℝ) + 2 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    set t : ℝ := (1 : ℝ) / (p : ℝ)
    have ht0 : 0 < t := by positivity
    have ht_half : t ≤ 1 / 2 := by
      dsimp [t]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have h1mt : 0 < 1 - t := by linarith
    have hinv : Real.log ((1 - t)⁻¹) ≤ (1 - t)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1mt)
    rw [Real.log_inv] at hinv
    have hrat : (1 - t)⁻¹ - 1 ≤ t + 2 * t ^ 2 := by
      have heq : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp; ring
      rw [heq, div_le_iff₀ h1mt]
      have ht2 : 0 ≤ t ^ 2 * (1 - 2 * t) := mul_nonneg (sq_nonneg t) (by linarith)
      linarith
    have : t ^ 2 = (1 : ℝ) / ((p : ℝ) ^ 2) := by dsimp [t]; rw [one_div_pow]
    linarith
  have hsum_ub : ∑ p ∈ P, (-Real.log (1 - (1 : ℝ) / (p : ℝ))) ≤
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + 2 := by
    calc ∑ p ∈ P, (-Real.log (1 - (1 : ℝ) / (p : ℝ)))
        ≤ ∑ p ∈ P, ((1 : ℝ) / (p : ℝ) + 2 * ((1 : ℝ) / ((p : ℝ) ^ 2))) :=
          Finset.sum_le_sum hterm
      _ = (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + 2 * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + 2 := by
          linarith [sum_primes_inv_sq_le_one N]
  linarith

private lemma mertens_first_upper (K : ℕ) (hK : 1 ≤ K) :
    ∑ p ∈ (Finset.range (K + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log (K : ℝ) + 2 := by
  set P := (Finset.range (K + 1)).filter Nat.Prime
  have hprim : ∑ p ∈ P, Real.log (p : ℝ) ≤ (K : ℝ) * Real.log 4 := by
    have hle : (∏ p ∈ P, p : ℕ) ≤ 4 ^ K := primorial_le_four_pow K
    have hpos : (0 : ℝ) < ((∏ p ∈ P, p : ℕ) : ℝ) := by
      have hnp : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
      exact_mod_cast hnp
    have hlog := Real.log_le_log hpos (show ((∏ p ∈ P, p : ℕ) : ℝ) ≤ ((4 ^ K : ℕ) : ℝ) by
      exact_mod_cast hle)
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero), Nat.cast_pow, Real.log_pow] at hlog
    norm_num at hlog ⊢
    exact hlog
  have hfact_dvd : (∏ p ∈ P, p ^ (K / p)) ∣ K.factorial := by
    have hpair : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
        (∀ p ∈ s, p ^ (K / p) ∣ K.factorial) →
        (∏ p ∈ s, p ^ (K / p)) ∣ K.factorial := by
      intro s hs hd
      induction s using Finset.cons_induction with
      | empty => simp
      | cons p t hpt ih =>
        rw [Finset.prod_cons]
        have hp := hs p (Finset.mem_cons_self p t)
        have hcop : Nat.Coprime (p ^ (K / p)) (∏ q ∈ t, q ^ (K / q)) :=
          coprime_prod_right fun q hq =>
            ((Nat.coprime_primes hp (hs q (Finset.mem_cons_of_mem hq))).mpr
              (fun h => hpt (h ▸ hq))).pow _ _
        exact hcop.mul_dvd_of_dvd_of_dvd (hd p (Finset.mem_cons_self p t))
          (ih (fun q hq => hs q (Finset.mem_cons_of_mem hq))
            (fun q hq => hd q (Finset.mem_cons_of_mem hq)))
    refine hpair P (fun p hp => (Finset.mem_filter.mp hp).2) fun p hp => ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hcount : K / p ≤ (K.factorial).factorization p := by
      set M := (Finset.Icc 1 (K / p)).image (· * p)
      have hMsub : M ⊆ Finset.Icc 1 K := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        have hj1 := (Finset.mem_Icc.mp hj).1
        have hj2 := (Finset.mem_Icc.mp hj).2
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hj1 hpp.pos,
          le_trans (Nat.mul_le_mul_right p hj2) (Nat.div_mul_le_self K p)⟩
      have hMcard : M.card = K / p := by
        rw [Finset.card_image_of_injective _ (mul_left_injective₀ hpp.ne_zero), Nat.card_Icc,
          Nat.add_sub_cancel]
      have hpdvd : p ^ M.card ∣ ∏ x ∈ Finset.Icc 1 K, x := by
        have h1 : (∏ _x ∈ M, p) ∣ ∏ x ∈ M, x := Finset.prod_dvd_prod_of_dvd _ _ fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
          exact dvd_mul_left p j
        rw [Finset.prod_const] at h1
        exact dvd_trans h1 (Finset.prod_dvd_prod_of_subset _ _ _ hMsub)
      have hfeq : ∏ x ∈ Finset.Icc 1 K, x = K.factorial := by
        clear * -
        induction K with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]
      rw [hMcard, hfeq] at hpdvd
      exact (hpp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero K)).mp hpdvd
    exact dvd_trans (Nat.pow_dvd_pow p hcount) (Nat.ordProj_dvd K.factorial p)
  have hfact_le : K.factorial ≤ K ^ K := Nat.factorial_le_pow K
  have hprod_le : (∏ p ∈ P, p ^ (K / p)) ≤ K ^ K :=
    le_trans (Nat.le_of_dvd (Nat.factorial_pos K) hfact_dvd) hfact_le
  have hlog_fact : ∑ p ∈ P, ((K / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤ (K : ℝ) * Real.log (K : ℝ) := by
    have hpos : (0 : ℝ) < ((∏ p ∈ P, p ^ (K / p) : ℕ) : ℝ) := by
      have hnp : 0 < ∏ p ∈ P, p ^ (K / p) :=
        Finset.prod_pos fun p hp => Nat.one_le_pow _ _ (Finset.mem_filter.mp hp).2.pos
      exact_mod_cast hnp
    have hlog := Real.log_le_log hpos (show ((∏ p ∈ P, p ^ (K / p) : ℕ) : ℝ) ≤ ((K ^ K : ℕ) : ℝ) by
      exact_mod_cast hprod_le)
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      exact_mod_cast (pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero)),
      Nat.cast_pow, Real.log_pow] at hlog
    simpa [Real.log_pow] using hlog
  have hfloor : ∀ p ∈ P, (K : ℝ) / (p : ℝ) - 1 ≤ ((K / p : ℕ) : ℝ) := by
    intro p hp
    have hpp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    have hmod : K = p * (K / p) + K % p := (Nat.div_add_mod K p).symm
    have hlt : K % p < p := Nat.mod_lt K (Finset.mem_filter.mp hp).2.pos
    have hkr : (K : ℝ) < (p : ℝ) * (((K / p : ℕ) : ℝ) + 1) := by
      have : K < p * (K / p + 1) := by rw [mul_add, mul_one]; omega
      exact_mod_cast this
    rw [div_sub_one hpp.ne', div_le_iff₀ hpp]
    linarith
  have hsum_k : (K : ℝ) * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ≤
      (K : ℝ) * Real.log (K : ℝ) + (K : ℝ) * Real.log 4 := by
    have h1 : ∑ p ∈ P, ((K : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) ≤
        ∑ p ∈ P, ((K / p : ℕ) : ℝ) * Real.log (p : ℝ) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hfloor p hp)
        (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
    have h2 : ∑ p ∈ P, ((K : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) =
        (K : ℝ) * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) - ∑ p ∈ P, Real.log (p : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hdiv : ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (K : ℝ) + Real.log 4 := by
    have : (K : ℝ) * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ≤
        (K : ℝ) * (Real.log (K : ℝ) + Real.log 4) := by linarith
    exact le_of_mul_le_mul_left this hKpos
  have hlog4 : Real.log 4 ≤ 2 := by
    have h2 : Real.log 2 ≤ 1 :=
      le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
    linarith
  linarith

private lemma mertens_upper (Y : ℕ) (hY : 3 ≤ Y) :
    ∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (Y : ℝ)) + 12 := by
  set M : ℕ := Nat.floor (Real.log (Y : ℝ)) + 1
  have hlogY_ge1 : (1 : ℝ) ≤ Real.log (Y : ℝ) := by
    have h3 : Real.exp 1 ≤ 3 := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
      have hmul : Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      have h1 : Real.exp (1 / 2) * (1 / 2) ≤ 1 := by
        nlinarith [Real.exp_pos (1 / 2)]
      have h2 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      have h4 := Real.add_one_le_exp (-(1 / 3 : ℝ))
      have hm3 : Real.exp (1 / 3) * Real.exp (-(1 / 3 : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      have he3 : Real.exp (1 / 3) ≤ 3 / 2 := by nlinarith [Real.exp_pos (1 / 3)]
      have hcube : Real.exp 1 = Real.exp (1 / 3) * Real.exp (1 / 3) * Real.exp (1 / 3) := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      have h5 := Real.add_one_le_exp (-(1 / 4 : ℝ))
      have hm4 : Real.exp (1 / 4) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      have he4 : Real.exp (1 / 4) ≤ 4 / 3 := by nlinarith [Real.exp_pos (1 / 4)]
      have hq : Real.exp 1 = (Real.exp (1 / 4)) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hp4 : (Real.exp (1 / 4)) ^ 4 ≤ (4 / 3 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le he4 4
      have h6 := Real.add_one_le_exp (-(1 / 6 : ℝ))
      have hm6 : Real.exp (1 / 6) * Real.exp (-(1 / 6 : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      have he6 : Real.exp (1 / 6) ≤ 6 / 5 := by nlinarith [Real.exp_pos (1 / 6)]
      have hs6 : Real.exp 1 = (Real.exp (1 / 6)) ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hp6 : (Real.exp (1 / 6)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
        pow_le_pow_left₀ (Real.exp_pos _).le he6 6
      linarith [show (6 / 5 : ℝ) ^ 6 ≤ 3 by norm_num]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Y : ℝ) := Real.log_le_log (Real.exp_pos 1)
          (le_trans h3 (by exact_mod_cast hY))
  have hM2 : 2 ≤ M := by
    have : 1 ≤ Nat.floor (Real.log (Y : ℝ)) := Nat.le_floor (by exact_mod_cast hlogY_ge1)
    omega
  have hY_lt_expM : (Y : ℝ) < Real.exp (M : ℝ) := by
    have hlt : Real.log (Y : ℝ) < (M : ℝ) := by
      dsimp [M]; push_cast
      exact Nat.lt_floor_add_one (Real.log (Y : ℝ))
    calc (Y : ℝ) = Real.exp (Real.log (Y : ℝ)) := (Real.exp_log (by positivity)).symm
      _ < Real.exp (M : ℝ) := Real.exp_lt_exp.mpr hlt
  have hM_le_2log : (M : ℝ) ≤ 2 * Real.log (Y : ℝ) := by
    have hle : (Nat.floor (Real.log (Y : ℝ)) : ℝ) ≤ Real.log (Y : ℝ) :=
      Nat.floor_le (by linarith)
    dsimp [M]; push_cast; linarith
  set PY := (Finset.range (Y + 1)).filter Nat.Prime
  set E : ℕ → ℕ := fun m => Nat.floor (Real.exp (m : ℝ))
  have hle_E : ∀ p m : ℕ, p ≤ E m ↔ (p : ℝ) ≤ Real.exp (m : ℝ) := fun p m =>
    Nat.le_floor_iff (Real.exp_pos (m : ℝ)).le
  set A : ℕ → ℝ := fun m =>
    ∑ p ∈ PY.filter (fun p => p ≤ E m), Real.log (p : ℝ) / (p : ℝ)
  have hA_bound : ∀ m : ℕ, 1 ≤ m → A m ≤ (m : ℝ) + 2 := by
    intro m _
    set K := E m
    have hK1 : 1 ≤ K := Nat.le_floor
      (by simp [Real.one_le_exp (show (0 : ℝ) ≤ (m : ℝ) by positivity)])
    have hsub : PY.filter (fun p => p ≤ E m) ⊆ (Finset.range (K + 1)).filter Nat.Prime := by
      intro p hp
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_filter.mp h1.1
      have hple : p ≤ K := h1.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2.2⟩
    have hK_le : (K : ℝ) ≤ Real.exp (m : ℝ) := Nat.floor_le (Real.exp_pos _).le
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    calc A m ≤ ∑ p ∈ (Finset.range (K + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
            have hp1 : (1 : ℝ) ≤ (p : ℝ) :=
              by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
            exact div_nonneg (Real.log_nonneg hp1) (by linarith)
      _ ≤ Real.log (K : ℝ) + 2 := mertens_first_upper K hK1
      _ ≤ Real.log (Real.exp (m : ℝ)) + 2 := by linarith [Real.log_le_log hK_pos hK_le]
      _ = (m : ℝ) + 2 := by rw [Real.log_exp]
  set Psmall := PY.filter (fun p => p ≤ E 1)
  set Plarge := PY.filter (fun p => ¬ p ≤ E 1)
  have hsplit : ∑ p ∈ PY, (1 : ℝ) / (p : ℝ) =
      (∑ p ∈ Psmall, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ Plarge, (1 : ℝ) / (p : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not PY (fun p => p ≤ E 1)
      (fun p => (1 : ℝ) / (p : ℝ))).symm
  have hsmall_le : ∑ p ∈ Psmall, (1 : ℝ) / (p : ℝ) ≤ 1 := by
    have hsub : Psmall ⊆ {2} := by
      intro p hp
      have h1 := Finset.mem_filter.mp hp
      have hpp := (Finset.mem_filter.mp h1.1).2
      have he3 : Real.exp 1 < 3 := by
        have h6 := Real.add_one_le_exp (-(1 / 6 : ℝ))
        have hm6 : Real.exp (1 / 6) * Real.exp (-(1 / 6 : ℝ)) = 1 := by
          rw [← Real.exp_add]; simp
        have he6 : Real.exp (1 / 6) ≤ 6 / 5 := by nlinarith [Real.exp_pos (1 / 6)]
        have hs6 : Real.exp 1 = (Real.exp (1 / 6)) ^ 6 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hp6 : (Real.exp (1 / 6)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
          pow_le_pow_left₀ (Real.exp_pos _).le he6 6
        linarith [show (6 / 5 : ℝ) ^ 6 < 3 by norm_num]
      have hplt3 : (p : ℝ) < 3 := lt_of_le_of_lt ((hle_E p 1).mp h1.2) (by simpa using he3)
      have hp_nat : p < 3 := by exact_mod_cast hplt3
      have := hpp.two_le
      exact Finset.mem_singleton.mpr (by omega)
    calc ∑ p ∈ Psmall, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ ({2} : Finset ℕ), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 / 2 := by norm_num
      _ ≤ 1 := by norm_num
  have hlarge_blocks : ∑ p ∈ Plarge, (1 : ℝ) / (p : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 (M - 1), (1 / (m : ℝ)) * (A (m + 1) - A m) := by
    set blk : ℕ → Finset ℕ := fun m => PY.filter (fun p => E m < p ∧ p ≤ E (m + 1))
    have hdiff : ∀ m : ℕ, A (m + 1) - A m =
        ∑ p ∈ blk m, Real.log (p : ℝ) / (p : ℝ) := by
      intro m
      set S1 := PY.filter (fun p => p ≤ E m)
      set S2 := PY.filter (fun p => p ≤ E (m + 1))
      have hEm : E m ≤ E (m + 1) := Nat.floor_mono
        (Real.exp_le_exp.mpr (by exact_mod_cast Nat.le_succ m))
      have hsub : S1 ⊆ S2 := fun p hp => by
        have h := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨h.1, le_trans h.2 hEm⟩
      have hsdiff : S2 \ S1 = blk m := by
        ext p
        simp only [S1, S2, blk, Finset.mem_sdiff, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hp1, hp2⟩, hn⟩; exact ⟨hp1, lt_of_not_ge fun h => hn ⟨hp1, h⟩, hp2⟩
        · rintro ⟨hp1, hp2, hp3⟩
          exact ⟨⟨hp1, hp3⟩, fun h => not_le_of_gt hp2 h.2⟩
      have hadd : ∑ p ∈ S2 \ S1, Real.log (p : ℝ) / (p : ℝ) + A m = A (m + 1) :=
        Finset.sum_sdiff hsub
      rw [← hsdiff]
      linarith
    have hblock : ∀ m ∈ Finset.Icc 1 (M - 1),
        ∑ p ∈ blk m, (1 : ℝ) / (p : ℝ) ≤ (1 / (m : ℝ)) * (A (m + 1) - A m) := by
      intro m hm
      have hm1 : (0 : ℝ) < (m : ℝ) := by
        have := (Finset.mem_Icc.mp hm).1; positivity
      rw [hdiff m, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hgt : Real.exp (m : ℝ) < (p : ℝ) := by
        by_contra hle
        exact absurd ((hle_E p m).mpr (le_of_not_gt hle))
          (not_le_of_gt (Finset.mem_filter.mp hp).2.1)
      have hlog : (m : ℝ) ≤ Real.log (p : ℝ) := by
        rw [← Real.log_exp (m : ℝ)]
        exact (Real.log_lt_log (Real.exp_pos _) hgt).le
      have hrat : (1 : ℝ) ≤ (1 / (m : ℝ)) * Real.log (p : ℝ) := by
        rw [one_div, inv_mul_eq_div, one_le_div hm1]
        exact hlog
      calc (1 : ℝ) / (p : ℝ) = 1 * ((1 : ℝ) / (p : ℝ)) := (one_mul _).symm
        _ ≤ ((1 / (m : ℝ)) * Real.log (p : ℝ)) * ((1 : ℝ) / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hrat (by positivity)
        _ = (1 / (m : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
    have hunion : Plarge = (Finset.Icc 1 (M - 1)).biUnion blk := by
      ext p
      have hlt_E : ∀ a b : ℕ, E b < a ↔ Real.exp (b : ℝ) < (a : ℝ) := fun a b => by
        rw [← not_le, hle_E, not_le]
      simp only [Plarge, blk, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
        hlt_E, hle_E, not_le]
      constructor
      · rintro ⟨hpY, hgt1⟩
        have hgt1' : Real.exp 1 < (p : ℝ) := by simpa using hgt1
        have hpleY : p ≤ Y := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hpY).1; omega
        have hplt : (p : ℝ) < Real.exp (M : ℝ) :=
          lt_of_le_of_lt (by exact_mod_cast hpleY) hY_lt_expM
        have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans (Real.exp_pos 1) hgt1'
        have hlogp : 1 < Real.log (p : ℝ) := by
          rw [← Real.log_exp 1]
          exact Real.log_lt_log (Real.exp_pos 1) hgt1'
        have hlogpM : Real.log (p : ℝ) < (M : ℝ) := by
          rw [← Real.log_exp (M : ℝ)]
          exact Real.log_lt_log hp_pos hplt
        set m := Nat.floor (Real.log (p : ℝ))
        have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hlogp.le)
        have hmM : m ≤ M - 1 := by
          have : m < M := (Nat.floor_lt (by linarith)).mpr hlogpM
          omega
        by_cases heq : Real.exp (m : ℝ) = (p : ℝ)
        · have hm2 : 2 ≤ m := by
            by_contra hlt2
            have hm1' : m = 1 := by omega
            rw [hm1', Nat.cast_one] at heq
            linarith
          refine ⟨m - 1, ⟨by omega, by omega⟩, hpY, ?_, ?_⟩
          · rw [← heq]
            exact Real.exp_lt_exp.mpr (by exact_mod_cast (show m - 1 < m by omega))
          · have hm_eq : m - 1 + 1 = m := by omega
            rw [hm_eq, heq]
        · refine ⟨m, ⟨hm1, hmM⟩, hpY, ?_, ?_⟩
          · have hle : Real.exp (m : ℝ) ≤ (p : ℝ) := by
              rw [← Real.exp_log hp_pos]
              exact Real.exp_le_exp.mpr (Nat.floor_le (by linarith))
            exact lt_of_le_of_ne hle heq
          · rw [← Real.exp_log hp_pos]
            exact Real.exp_le_exp.mpr (by
              push_cast; exact (Nat.lt_floor_add_one (Real.log (p : ℝ))).le)
      · rintro ⟨m, ⟨hm1, _⟩, hpY, hgt, _⟩
        have h1m : ((1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        exact ⟨hpY, lt_of_le_of_lt (Real.exp_le_exp.mpr h1m) hgt⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 (M - 1)) : Set ℕ) blk := by
      intro m₁ _ m₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : E (m₁ + 1) ≤ E m₂ := Nat.floor_mono
            (Real.exp_le_exp.mpr (by exact_mod_cast (show m₁ + 1 ≤ m₂ by omega)))
          omega
        · have : E (m₂ + 1) ≤ E m₁ := Nat.floor_mono
            (Real.exp_le_exp.mpr (by exact_mod_cast (show m₂ + 1 ≤ m₁ by omega)))
          omega
    rw [hunion, Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum hblock
  have habel : ∀ K : ℕ, 1 ≤ K →
      ∑ m ∈ Finset.Icc 1 K, (1 / (m : ℝ)) * (A (m + 1) - A m) =
        A (K + 1) / (K : ℝ) - A 1 +
          ∑ m ∈ Finset.Icc 2 K, A m * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, one_mul]
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      ring
    | succ r hr ihr =>
      rw [Finset.sum_Icc_succ_top (by omega), ihr, Finset.sum_Icc_succ_top (by omega)]
      push_cast
      ring
  have hA1_nn : 0 ≤ A 1 := Finset.sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg
      (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.one_le))
      (by positivity)
  have hK1 : 1 ≤ M - 1 := by omega
  have habel_ub : ∑ m ∈ Finset.Icc 1 (M - 1), (1 / (m : ℝ)) * (A (m + 1) - A m) ≤
      Real.log (M : ℝ) + 10 := by
    rw [habel (M - 1) hK1, show M - 1 + 1 = M by omega]
    have hterm1 : A M / ((M - 1 : ℕ) : ℝ) ≤ 4 := by
      have hAM := hA_bound M (by omega)
      have hpos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hpos]
      have hm1r : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      linarith
    have hterm2 : ∑ m ∈ Finset.Icc 2 (M - 1), A m * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) ≤
        Real.log (M : ℝ) + 6 := by
      have hstep : ∀ m ∈ Finset.Icc 2 (M - 1),
          A m * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) ≤
            1 / ((m : ℝ) - 1) + 2 / (((m : ℝ) - 1) ^ 2) := by
        intro m hm
        have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmr : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        have hdiff_nn : 0 ≤ 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
          have hm1p : (0 : ℝ) < (m : ℝ) - 1 := by linarith
          have hmp : (0 : ℝ) < (m : ℝ) := by linarith
          have : 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / (((m : ℝ) - 1) * (m : ℝ)) := by
            field_simp; ring
          rw [this]; positivity
        calc A m * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ))
            ≤ ((m : ℝ) + 2) * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) :=
              mul_le_mul_of_nonneg_right (hA_bound m (by omega)) hdiff_nn
          _ = 1 / ((m : ℝ) - 1) + 2 / (((m : ℝ) - 1) * (m : ℝ)) := by
              have hm1ne : (m : ℝ) - 1 ≠ 0 := by linarith
              have hmne : (m : ℝ) ≠ 0 := by linarith
              field_simp; ring
          _ ≤ 1 / ((m : ℝ) - 1) + 2 / (((m : ℝ) - 1) ^ 2) := by
              refine add_le_add_right ?_ _
              rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
              nlinarith
      calc ∑ m ∈ Finset.Icc 2 (M - 1), A m * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ))
          ≤ (∑ m ∈ Finset.Icc 2 (M - 1), 1 / ((m : ℝ) - 1)) +
              2 * ∑ m ∈ Finset.Icc 2 (M - 1), (1 : ℝ) / (((m : ℝ) - 1) ^ 2) := by
            calc _ ≤ ∑ m ∈ Finset.Icc 2 (M - 1),
                  (1 / ((m : ℝ) - 1) + 2 * ((1 : ℝ) / (((m : ℝ) - 1) ^ 2))) :=
                  Finset.sum_le_sum fun m hm => by simpa [div_eq_mul_inv, mul_comm] using hstep m hm
              _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (Real.log (M : ℝ) + 1) + 2 * 2 := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            · by_cases hM3 : 3 ≤ M
              · have hshift : ∑ m ∈ Finset.Icc 2 (M - 1), (1 : ℝ) / ((m : ℝ) - 1) =
                    ∑ k ∈ Finset.Icc 1 (M - 2), (1 : ℝ) / (k : ℝ) := by
                  refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
                  · intro m hm
                    have := Finset.mem_Icc.mp hm
                    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                  · intro a ha b hb hab
                    have := (Finset.mem_Icc.mp ha).1
                    have := (Finset.mem_Icc.mp hb).1
                    omega
                  · intro k hk
                    have := Finset.mem_Icc.mp hk
                    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro m hm
                    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
                    rw [Nat.cast_sub hm1, Nat.cast_one]
                rw [hshift]
                refine le_trans (harmonic_le_log_add_one (M - 2) (by omega)) ?_
                have hlm : Real.log ((M - 2 : ℕ) : ℝ) ≤ Real.log (M : ℝ) :=
                  Real.log_le_log (by exact_mod_cast (show 0 < M - 2 by omega))
                    (by exact_mod_cast (show M - 2 ≤ M by omega))
                linarith
              · have hMeq : M = 2 := by omega
                rw [hMeq, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
                have : (0 : ℝ) ≤ Real.log ((2 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
                linarith
            · by_cases hM3 : 3 ≤ M
              · have hshift : ∑ m ∈ Finset.Icc 2 (M - 1), (1 : ℝ) / (((m : ℝ) - 1) ^ 2) =
                    ∑ k ∈ Finset.Icc 1 (M - 2), (1 : ℝ) / ((k : ℝ) ^ 2) := by
                  refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
                  · intro m hm
                    have := Finset.mem_Icc.mp hm
                    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                  · intro a ha b hb hab
                    have := (Finset.mem_Icc.mp ha).1
                    have := (Finset.mem_Icc.mp hb).1
                    omega
                  · intro k hk
                    have := Finset.mem_Icc.mp hk
                    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro m hm
                    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
                    rw [Nat.cast_sub hm1, Nat.cast_one]
                rw [hshift]
                by_cases hM4 : 4 ≤ M
                · have hsp : Finset.Icc 1 (M - 2) = insert 1 (Finset.Icc 2 (M - 2)) := by
                    ext k
                    simp only [Finset.mem_Icc, Finset.mem_insert]
                    omega
                  rw [hsp, Finset.sum_insert (by simp)]
                  have ht := sum_inv_sq_tail 1 (M - 2) le_rfl
                  norm_num at ht ⊢
                  linarith
                · have : M - 2 = 1 := by omega
                  rw [this]; norm_num
              · have hMeq : M = 2 := by omega
                rw [hMeq, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
                norm_num
        _ ≤ Real.log (M : ℝ) + 6 := by linarith
    linarith
  have hlogM : Real.log (M : ℝ) ≤ Real.log (Real.log (Y : ℝ)) + 1 := by
    calc Real.log (M : ℝ) ≤ Real.log (2 * Real.log (Y : ℝ)) :=
          Real.log_le_log (by positivity) hM_le_2log
      _ = Real.log 2 + Real.log (Real.log (Y : ℝ)) :=
          Real.log_mul (by norm_num) (by linarith)
      _ ≤ Real.log (Real.log (Y : ℝ)) + 1 := by
          have : Real.log 2 ≤ 1 :=
            le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
          linarith
  linarith

private lemma card_exact_prime_dvd (X p : ℕ) (hp : 1 ≤ p) :
    ((Finset.Icc 1 X).filter (fun n => p ∣ n ∧ ¬ p ^ 2 ∣ n)).card = X / p - X / p ^ 2 := by
  set A := (Finset.Icc 1 X).filter (fun n => p ∣ n)
  set B := (Finset.Icc 1 X).filter (fun n => p ^ 2 ∣ n)
  have hsub : B ⊆ A := fun n hn => by
    have h := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨h.1, dvd_trans ⟨p, by ring⟩ h.2⟩
  have hsdiff : A \ B = (Finset.Icc 1 X).filter (fun n => p ∣ n ∧ ¬ p ^ 2 ∣ n) := by
    ext n
    simp only [A, B, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hmult : ∀ d : ℕ, 1 ≤ d → ((Finset.Icc 1 X).filter (fun n => d ∣ n)).card = X / d := by
    intro d hd
    have heq : (Finset.Icc 1 X).filter (fun n => d ∣ n) =
        (Finset.Icc 1 (X / d)).image (· * d) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hn1, hnX⟩, ⟨q, rfl⟩⟩
        have hq1 : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with rfl | hqp
          · simp at hn1
          · exact hqp
        exact ⟨q, ⟨hq1, Nat.le_div_iff_mul_le hd |>.mpr (by linarith)⟩, mul_comm q d⟩
      · rintro ⟨q, ⟨hq1, hqX⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hq1 hd, (Nat.le_div_iff_mul_le hd).mp hqX⟩, dvd_mul_left d q⟩
    rw [heq, Finset.card_image_of_injective _ (mul_left_injective₀ (by omega)),
      Nat.card_Icc, Nat.add_sub_cancel]
  rw [← hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hmult p hp,
    hmult (p ^ 2) (Nat.one_le_pow 2 p hp)]

private lemma card_exact_two_primes_le (X p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (((Finset.Icc 1 X).filter
      (fun n => (p ∣ n ∧ ¬ p ^ 2 ∣ n) ∧ (q ∣ n ∧ ¬ q ^ 2 ∣ n))).card : ℝ) ≤
      (X : ℝ) * ((1 / (p : ℝ) - 1 / ((p : ℝ) ^ 2)) *
        (1 / (q : ℝ) - 1 / ((q : ℝ) ^ 2))) + 2 := by
  have hmult : ∀ d : ℕ, 1 ≤ d → ((Finset.Icc 1 X).filter (fun n => d ∣ n)).card = X / d := by
    intro d hd
    have heq : (Finset.Icc 1 X).filter (fun n => d ∣ n) =
        (Finset.Icc 1 (X / d)).image (· * d) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hn1, hnX⟩, ⟨k, rfl⟩⟩
        have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hkp
          · simp at hn1
          · exact hkp
        exact ⟨k, ⟨hk1, (Nat.le_div_iff_mul_le hd).mpr (by linarith)⟩, mul_comm k d⟩
      · rintro ⟨k, ⟨hk1, hkX⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hk1 hd, (Nat.le_div_iff_mul_le hd).mp hkX⟩, dvd_mul_left d k⟩
    rw [heq, Finset.card_image_of_injective _ (mul_left_injective₀ (by omega)),
      Nat.card_Icc, Nat.add_sub_cancel]
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  set U := (Finset.Icc 1 X).filter (fun n => p * q ∣ n)
  set B1 := (Finset.Icc 1 X).filter (fun n => p ^ 2 * q ∣ n)
  set B2 := (Finset.Icc 1 X).filter (fun n => p * q ^ 2 ∣ n)
  set B12 := (Finset.Icc 1 X).filter (fun n => p ^ 2 * q ^ 2 ∣ n)
  set T := (Finset.Icc 1 X).filter
    (fun n => (p ∣ n ∧ ¬ p ^ 2 ∣ n) ∧ (q ∣ n ∧ ¬ q ^ 2 ∣ n))
  have hsub1 : B1 ⊆ U := fun n hn => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hn).1, dvd_trans ⟨p, by ring⟩ (Finset.mem_filter.mp hn).2⟩
  have hsub2 : B2 ⊆ U := fun n hn => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hn).1, dvd_trans ⟨q, by ring⟩ (Finset.mem_filter.mp hn).2⟩
  have hbu : B1 ∪ B2 ⊆ U := Finset.union_subset hsub1 hsub2
  have hinter : B1 ∩ B2 = B12 := by
    ext n
    simp only [B1, B2, B12, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hn, h1⟩, ⟨_, h2⟩⟩
      refine ⟨hn, (hcop.pow 2 2).mul_dvd_of_dvd_of_dvd
        (dvd_trans ⟨q, by ring⟩ h1) (dvd_trans ⟨p, by ring⟩ h2)⟩
    · rintro ⟨hn, h12⟩
      exact ⟨⟨hn, dvd_trans ⟨q, by ring⟩ h12⟩, ⟨hn, dvd_trans ⟨p, by ring⟩ h12⟩⟩
  have hTeq : T = U \ (B1 ∪ B2) := by
    ext n
    simp only [T, U, B1, B2, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hn, ⟨hp1, hnp2⟩, ⟨hq1, hnq2⟩⟩
      refine ⟨⟨hn, hcop.mul_dvd_of_dvd_of_dvd hp1 hq1⟩, ?_⟩
      rintro (⟨_, h1⟩ | ⟨_, h2⟩)
      · exact hnp2 (dvd_trans ⟨q, by ring⟩ h1)
      · exact hnq2 (dvd_trans ⟨p, by ring⟩ h2)
    · rintro ⟨⟨hn, hpq⟩, hnot⟩
      have hp1 : p ∣ n := dvd_trans (dvd_mul_right p q) hpq
      have hq1 : q ∣ n := dvd_trans (dvd_mul_left q p) hpq
      refine ⟨hn,
        ⟨hp1, fun hp2 => hnot (Or.inl ⟨hn, (hcop.pow_left 2).mul_dvd_of_dvd_of_dvd hp2 hq1⟩)⟩,
        ⟨hq1, fun hq2 => hnot (Or.inr ⟨hn, (hcop.pow_right 2).mul_dvd_of_dvd_of_dvd hp1 hq2⟩)⟩⟩
  have hcard_ie : T.card + B1.card + B2.card = U.card + B12.card := by
    have h1 : T.card + (B1 ∪ B2).card = U.card := by
      rw [hTeq]
      exact Finset.card_sdiff_add_card_eq_card hbu
    have h2 : (B1 ∪ B2).card + (B1 ∩ B2).card = B1.card + B2.card :=
      Finset.card_union_add_card_inter B1 B2
    rw [hinter] at h2
    omega
  have hcU : U.card = X / (p * q) := hmult _ (Nat.mul_pos hp.pos hq.pos)
  have hp2pos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have hq2pos : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq.pos
  have hcB1 : B1.card = X / (p ^ 2 * q) := hmult _ (Nat.mul_pos hp2pos hq.pos)
  have hcB2 : B2.card = X / (p * q ^ 2) := hmult _ (Nat.mul_pos hp.pos hq2pos)
  have hcB12 : B12.card = X / (p ^ 2 * q ^ 2) := hmult _ (Nat.mul_pos hp2pos hq2pos)
  have hcast : (T.card : ℝ) + (B1.card : ℝ) + (B2.card : ℝ) = (U.card : ℝ) + (B12.card : ℝ) := by
    exact_mod_cast hcard_ie
  have hub : ∀ d : ℕ, 1 ≤ d → ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := fun d hd => by
    have hdp : (0 : ℝ) < (d : ℝ) := by positivity
    rw [le_div_iff₀ hdp]
    exact_mod_cast Nat.div_mul_le_self X d
  have hlb : ∀ d : ℕ, 1 ≤ d → (X : ℝ) / (d : ℝ) - 1 ≤ ((X / d : ℕ) : ℝ) := fun d hd => by
    have hdp : (0 : ℝ) < (d : ℝ) := by positivity
    rw [div_sub_one hdp.ne', div_le_iff₀ hdp]
    have : X < (X / d + 1) * d := by
      rw [add_mul, one_mul, mul_comm (X / d) d]
      have h1 := (Nat.div_add_mod X d).symm
      have h2 := Nat.mod_lt X hd
      omega
    have hr : (X : ℝ) < (((X / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast this
    linarith
  have hu1 := hub (p * q) (Nat.mul_pos hp.pos hq.pos)
  have hu12 := hub (p ^ 2 * q ^ 2) (Nat.mul_pos hp2pos hq2pos)
  have hl1 := hlb (p ^ 2 * q) (Nat.mul_pos hp2pos hq.pos)
  have hl2 := hlb (p * q ^ 2) (Nat.mul_pos hp.pos hq2pos)
  rw [hcU, hcB1, hcB2, hcB12] at hcast
  have halg : (X : ℝ) / ((p * q : ℕ) : ℝ) + (X : ℝ) / ((p ^ 2 * q ^ 2 : ℕ) : ℝ) -
      (X : ℝ) / ((p ^ 2 * q : ℕ) : ℝ) - (X : ℝ) / ((p * q ^ 2 : ℕ) : ℝ) =
      (X : ℝ) * ((1 / (p : ℝ) - 1 / ((p : ℝ) ^ 2)) *
        (1 / (q : ℝ) - 1 / ((q : ℝ) ^ 2))) := by
    push_cast
    ring
  linarith

private lemma turan_kubilius_no_exact_prime (X Y Z : ℕ) (hX : 1 ≤ X) :
    let P := (Finset.Icc (Y + 1) Z).filter Nat.Prime
    let S : ℝ := ∑ p ∈ P, ((1 : ℝ) / (p : ℝ) - (1 : ℝ) / ((p : ℝ) ^ 2))
    0 < S →
      (((Finset.Icc 1 X).filter
        (fun n => ∀ p ∈ P, ¬ (p ∣ n ∧ ¬ p ^ 2 ∣ n))).card : ℝ) ≤
        ((X : ℝ) * S + (P.card : ℝ) * (1 + 2 * S + 2 * (P.card : ℝ))) / (S ^ 2) := by
  intro P S hS
  set I : ℕ → ℕ → ℝ := fun p n => if p ∣ n ∧ ¬ p ^ 2 ∣ n then 1 else 0
  set W : ℕ → ℝ := fun n => ∑ p ∈ P, I p n
  set B := (Finset.Icc 1 X).filter (fun n => ∀ p ∈ P, ¬ (p ∣ n ∧ ¬ p ^ 2 ∣ n))
  have hB_le : (B.card : ℝ) * S ^ 2 ≤ ∑ n ∈ Finset.Icc 1 X, (W n - S) ^ 2 := by
    calc (B.card : ℝ) * S ^ 2 = ∑ _n ∈ B, S ^ 2 := by simp
      _ = ∑ n ∈ B, (W n - S) ^ 2 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have h0 : W n = 0 := Finset.sum_eq_zero fun p hp =>
            if_neg ((Finset.mem_filter.mp hn).2 p hp)
          rw [h0]; ring
      _ ≤ ∑ n ∈ Finset.Icc 1 X, (W n - S) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => sq_nonneg _
  have hsum_I : ∀ p ∈ P,
      (X : ℝ) * ((1 : ℝ) / (p : ℝ) - (1 : ℝ) / ((p : ℝ) ^ 2)) - 1 ≤
        ∑ n ∈ Finset.Icc 1 X, I p n ∧
      ∑ n ∈ Finset.Icc 1 X, I p n ≤
        (X : ℝ) * ((1 : ℝ) / (p : ℝ) - (1 : ℝ) / ((p : ℝ) ^ 2)) + 1 := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hce : ∑ n ∈ Finset.Icc 1 X, I p n = (((X / p - X / p ^ 2 : ℕ) : ℝ)) := by
      have : ∑ n ∈ Finset.Icc 1 X, I p n =
          (((Finset.Icc 1 X).filter (fun n => p ∣ n ∧ ¬ p ^ 2 ∣ n)).card : ℝ) := by
        simp [I, Finset.sum_boole]
      rw [this, card_exact_prime_dvd X p hpp.pos]
    have hpp_pos : 0 < p := hpp.pos
    have hle_div : X / p ^ 2 ≤ X / p := Nat.div_le_div_left (by nlinarith [hpp.two_le]) hpp_pos
    rw [hce, Nat.cast_sub hle_div]
    have h1u : ((X / p : ℕ) : ℝ) ≤ (X : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X p
    have h1l : (X : ℝ) / (p : ℝ) - 1 ≤ ((X / p : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < (p : ℝ) := by positivity
      rw [div_sub_one hpos.ne', div_le_iff₀ hpos]
      have : X < (X / p + 1) * p := by
        rw [add_mul, one_mul, mul_comm (X / p) p]
        have := (Nat.div_add_mod X p).symm; have := Nat.mod_lt X hpp.pos; omega
      have hr : (X : ℝ) < (((X / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast this
      linarith
    have h2u : ((X / p ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((p : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X (p ^ 2)
    have h2l : (X : ℝ) / ((p : ℝ) ^ 2) - 1 ≤ ((X / p ^ 2 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      rw [div_sub_one hpos.ne', div_le_iff₀ hpos]
      have hp2pos : 0 < p ^ 2 := by positivity
      have : X < (X / p ^ 2 + 1) * p ^ 2 := by
        rw [add_mul, one_mul, mul_comm (X / p ^ 2) (p ^ 2)]
        have := (Nat.div_add_mod X (p ^ 2)).symm; have := Nat.mod_lt X hp2pos; omega
      have hr : (X : ℝ) < (((X / p ^ 2 : ℕ) : ℝ) + 1) * ((p : ℝ) ^ 2) := by exact_mod_cast this
      linarith
    have halg : (X : ℝ) / (p : ℝ) - (X : ℝ) / ((p : ℝ) ^ 2) =
        (X : ℝ) * ((1 : ℝ) / (p : ℝ) - (1 : ℝ) / ((p : ℝ) ^ 2)) := by ring
    exact ⟨by linarith, by linarith⟩
  have hsum_W_lb : (X : ℝ) * S - (P.card : ℝ) ≤ ∑ n ∈ Finset.Icc 1 X, W n := by
    dsimp [W]
    rw [Finset.sum_comm]
    calc (X : ℝ) * S - (P.card : ℝ)
        = ∑ p ∈ P, ((X : ℝ) * ((1 : ℝ) / (p : ℝ) - (1 : ℝ) / ((p : ℝ) ^ 2)) - 1) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [S]
      _ ≤ ∑ p ∈ P, ∑ n ∈ Finset.Icc 1 X, I p n :=
          Finset.sum_le_sum fun p hp => (hsum_I p hp).1
  have hsum_W2_ub : ∑ n ∈ Finset.Icc 1 X, (W n) ^ 2 ≤
      (X : ℝ) * S ^ 2 + (X : ℝ) * S + (P.card : ℝ) + 2 * (P.card : ℝ) ^ 2 := by
    have hexp : ∑ n ∈ Finset.Icc 1 X, (W n) ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Finset.Icc 1 X, I p n * I q n := by
      calc ∑ n ∈ Finset.Icc 1 X, (W n) ^ 2
          = ∑ n ∈ Finset.Icc 1 X, ∑ p ∈ P, ∑ q ∈ P, I p n * I q n := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
        _ = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Finset.Icc 1 X, I p n * I q n := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    have hpair : ∀ p ∈ P, ∀ q ∈ P,
        ∑ n ∈ Finset.Icc 1 X, I p n * I q n ≤
          if p = q then
            (X : ℝ) * ((1 : ℝ) / (p : ℝ) - (1 : ℝ) / ((p : ℝ) ^ 2)) + 1
          else
            (X : ℝ) * (((1 : ℝ) / (p : ℝ) - (1 : ℝ) / ((p : ℝ) ^ 2)) *
              ((1 : ℝ) / (q : ℝ) - (1 : ℝ) / ((q : ℝ) ^ 2))) + 2 := by
      intro p hp q hq
      split_ifs with heq
      · subst heq
        have hsq : ∀ n, I p n * I p n = I p n := fun n => by
          dsimp [I]; split_ifs <;> norm_num
        simp_rw [hsq]
        exact (hsum_I p hp).2
      · have hprod : ∑ n ∈ Finset.Icc 1 X, I p n * I q n =
            (((Finset.Icc 1 X).filter
              (fun n => (p ∣ n ∧ ¬ p ^ 2 ∣ n) ∧ (q ∣ n ∧ ¬ q ^ 2 ∣ n))).card : ℝ) := by
          have : ∀ n, I p n * I q n =
              if (p ∣ n ∧ ¬ p ^ 2 ∣ n) ∧ (q ∣ n ∧ ¬ q ^ 2 ∣ n) then (1 : ℝ) else 0 := by
            intro n; dsimp [I]
            by_cases h1 : p ∣ n ∧ ¬ p ^ 2 ∣ n <;> by_cases h2 : q ∣ n ∧ ¬ q ^ 2 ∣ n <;>
              simp [h1, h2]
          simp_rw [this, Finset.sum_boole]
        rw [hprod]
        exact card_exact_two_primes_le X p q (Finset.mem_filter.mp hp).2
          (Finset.mem_filter.mp hq).2 heq
    have hmu_nn : ∀ p ∈ P, 0 ≤ (1 : ℝ) / (p : ℝ) - (1 : ℝ) / ((p : ℝ) ^ 2) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : (1 : ℝ) / ((p : ℝ) ^ 2) ≤ (1 : ℝ) / (p : ℝ) :=
        one_div_le_one_div_of_le (by linarith) (by nlinarith)
      linarith
    rw [hexp]
    calc ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Finset.Icc 1 X, I p n * I q n
        ≤ ∑ p ∈ P, ∑ q ∈ P,
            ((if p = q then
                (X : ℝ) * ((1 : ℝ) / (p : ℝ) - (1 : ℝ) / ((p : ℝ) ^ 2)) + 1
              else 0) +
             ((X : ℝ) * (((1 : ℝ) / (p : ℝ) - (1 : ℝ) / ((p : ℝ) ^ 2)) *
                ((1 : ℝ) / (q : ℝ) - (1 : ℝ) / ((q : ℝ) ^ 2))) + 2)) := by
          refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
          refine le_trans (hpair p hp q hq) ?_
          have hnn : 0 ≤ (X : ℝ) * (((1 : ℝ) / (p : ℝ) - (1 : ℝ) / ((p : ℝ) ^ 2)) *
              ((1 : ℝ) / (q : ℝ) - (1 : ℝ) / ((q : ℝ) ^ 2))) :=
            mul_nonneg (by positivity) (mul_nonneg (hmu_nn p hp) (hmu_nn q hq))
          split_ifs <;> linarith
      _ = (X : ℝ) * S + (P.card : ℝ) + ((X : ℝ) * S ^ 2 + 2 * (P.card : ℝ) ^ 2) := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · simp only [Finset.sum_ite_eq]
            have : ∑ p ∈ P, (if p ∈ P then
                (X : ℝ) * ((1 : ℝ) / (p : ℝ) - (1 : ℝ) / ((p : ℝ) ^ 2)) + 1 else 0) =
                ∑ p ∈ P, ((X : ℝ) * ((1 : ℝ) / (p : ℝ) - (1 : ℝ) / ((p : ℝ) ^ 2)) + 1) :=
              Finset.sum_congr rfl fun p hp => if_pos hp
            rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
            simp [S]
          · congr 1
            · calc ∑ x ∈ P, ∑ y ∈ P,
                    (X : ℝ) * ((1 / (x : ℝ) - 1 / (x : ℝ) ^ 2) *
                      (1 / (y : ℝ) - 1 / (y : ℝ) ^ 2))
                  = (X : ℝ) * ∑ x ∈ P, ((1 / (x : ℝ) - 1 / (x : ℝ) ^ 2) * S) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [← Finset.mul_sum, ← Finset.mul_sum]
                _ = (X : ℝ) * S ^ 2 := by rw [← Finset.sum_mul, sq]
            · simp [sq, mul_assoc, mul_comm]
      _ = (X : ℝ) * S ^ 2 + (X : ℝ) * S + (P.card : ℝ) + 2 * (P.card : ℝ) ^ 2 := by ring
  have hexpand : ∑ n ∈ Finset.Icc 1 X, (W n - S) ^ 2 =
      (∑ n ∈ Finset.Icc 1 X, (W n) ^ 2) - 2 * S * (∑ n ∈ Finset.Icc 1 X, W n) +
        (X : ℝ) * S ^ 2 := by
    have : ∀ n, (W n - S) ^ 2 = (W n) ^ 2 - 2 * S * W n + S ^ 2 := fun _ => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  have hvar : (B.card : ℝ) * S ^ 2 ≤
      (X : ℝ) * S + (P.card : ℝ) * (1 + 2 * S + 2 * (P.card : ℝ)) := by
    have : 2 * S * ((X : ℝ) * S - (P.card : ℝ)) ≤ 2 * S * (∑ n ∈ Finset.Icc 1 X, W n) :=
      mul_le_mul_of_nonneg_left hsum_W_lb (by linarith)
    linarith
  rw [le_div_iff₀ (sq_pos_of_pos hS)]
  exact hvar

private lemma sum_divisorCount_le (X : ℕ) (hX : 1 ≤ X) :
    (∑ n ∈ Finset.Icc 1 X, (divisorCount n : ℝ)) ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) := by
  have hnat : ∑ n ∈ Finset.Icc 1 X, divisorCount n = ∑ d ∈ Finset.Icc 1 X, X / d := by
    unfold divisorCount
    have hcard : ∀ n ∈ Finset.Icc 1 X,
        n.divisors.card = ((Finset.Icc 1 X).filter (fun d => d ∣ n)).card := by
      intro n hn
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hnX := (Finset.mem_Icc.mp hn).2
      congr 1
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), le_trans (Nat.le_of_dvd hn1 hd) hnX⟩, hd⟩
      · rintro ⟨_, hd⟩
        exact ⟨hd, by omega⟩
    calc ∑ n ∈ Finset.Icc 1 X, n.divisors.card
        = ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X, (if d ∣ n then 1 else 0) :=
          Finset.sum_congr rfl fun n hn => by rw [hcard n hn, Finset.card_filter]
      _ = ∑ d ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X, (if d ∣ n then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 X, X / d := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [← Finset.card_filter]
          have hd1 := (Finset.mem_Icc.mp hd).1
          have heq : (Finset.Icc 1 X).filter (fun n => d ∣ n) =
              (Finset.Icc 1 (X / d)).image (· * d) := by
            ext n
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
            constructor
            · rintro ⟨⟨hn1, hnX⟩, ⟨k, rfl⟩⟩
              have hk1 : 1 ≤ k := by
                rcases Nat.eq_zero_or_pos k with rfl | hkp
                · simp at hn1
                · exact hkp
              exact ⟨k, ⟨hk1, (Nat.le_div_iff_mul_le hd1).mpr (by linarith)⟩, mul_comm k d⟩
            · rintro ⟨k, ⟨hk1, hkX⟩, rfl⟩
              exact ⟨⟨Nat.mul_pos hk1 hd1, (Nat.le_div_iff_mul_le hd1).mp hkX⟩,
                dvd_mul_left d k⟩
          rw [heq, Finset.card_image_of_injective _ (mul_left_injective₀ (by omega)),
            Nat.card_Icc, Nat.add_sub_cancel]
  have hcast : (∑ n ∈ Finset.Icc 1 X, (divisorCount n : ℝ)) =
      ∑ d ∈ Finset.Icc 1 X, ((X / d : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [hcast]
  calc ∑ d ∈ Finset.Icc 1 X, ((X / d : ℕ) : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 X, (X : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdp : (0 : ℝ) < (d : ℝ) := by
          have := (Finset.mem_Icc.mp hd).1; positivity
        rw [mul_one_div, le_div_iff₀ hdp]
        exact_mod_cast Nat.div_mul_le_self X d
    _ = (X : ℝ) * ∑ d ∈ Finset.Icc 1 X, (1 : ℝ) / (d : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_le_log_add_one X hX) (by positivity)

private lemma abundancyDom_b2_bound (X Y Z T : ℕ) (L : ℝ)
    (hXpos : (0 : ℝ) < (X : ℝ)) (hL200 : (200 : ℝ) ≤ L)
    (hY3 : 3 ≤ Y) (hY_gt : L ^ 5 - 1 < (Y : ℝ)) (hT_le : (T : ℝ) ≤ L ^ 2)
    (hT_gt : L ^ 2 - 1 < (T : ℝ)) :
    let P := (Finset.Icc (Y + 1) Z).filter Nat.Prime
    (((Finset.Icc 1 X).filter
      (fun n => ∃ p ∈ P, (p ∣ n ∧ ¬ p ^ 2 ∣ n) ∧
        p + 1 ≤ T * Nat.gcd (n / p) (p + 1))).card : ℝ) ≤ 2 * (X : ℝ) / L := by
  intro P
  set B2 := (Finset.Icc 1 X).filter
    (fun n => ∃ p ∈ P, (p ∣ n ∧ ¬ p ^ 2 ∣ n) ∧ p + 1 ≤ T * Nat.gcd (n / p) (p + 1))
  have hB2_sub : B2 ⊆ P.biUnion (fun p =>
      ((Finset.Icc 1 T).filter (fun u => u ∣ p + 1)).biUnion (fun u =>
        (Finset.Icc 1 (X / (p * ((p + 1) / u)))).image
          (fun r => r * ((p + 1) / u) * p))) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, p, hpP, ⟨hpd, _⟩, hle⟩
    have hn1 := (Finset.mem_Icc.mp hnI).1
    have hnX := (Finset.mem_Icc.mp hnI).2
    have hpp : p.Prime := (Finset.mem_filter.mp hpP).2
    set g := Nat.gcd (n / p) (p + 1)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
    have hg_dvd : g ∣ p + 1 := Nat.gcd_dvd_right _ _
    set u := (p + 1) / g
    have hug : u * g = p + 1 := Nat.div_mul_cancel hg_dvd
    have hu1 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with h0 | hup
      · rw [h0, zero_mul] at hug; omega
      · exact hup
    have huT : u ≤ T := Nat.le_of_mul_le_mul_right (by linarith : u * g ≤ T * g) hg_pos
    have hu_dvd : u ∣ p + 1 := ⟨g, hug.symm⟩
    have hp1_div_u : (p + 1) / u = g := by rw [← hug, Nat.mul_div_cancel_left _ (by omega)]
    rcases (Nat.gcd_dvd_left (n / p) (p + 1) : g ∣ n / p) with ⟨r, hr⟩
    have hnr : n = r * g * p := by
      have : n = (n / p) * p := (Nat.div_mul_cancel hpd).symm
      rw [this, hr, mul_comm g r]
    have hr1 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hrp
      · simp at hnr; omega
      · exact hrp
    have hr_le : r ≤ X / (p * g) :=
      (Nat.le_div_iff_mul_le (Nat.mul_pos hpp.pos hg_pos)).mpr (by
        have : r * (p * g) = n := by rw [hnr]; ring
        omega)
    refine Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_biUnion.mpr ⟨u,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, huT⟩, hu_dvd⟩,
      Finset.mem_image.mpr ⟨r, ?_, ?_⟩⟩⟩
    · rw [hp1_div_u]; exact Finset.mem_Icc.mpr ⟨hr1, hr_le⟩
    · rw [hp1_div_u]; exact hnr.symm
  have hcard_nat : B2.card ≤ ∑ p ∈ P, ∑ u ∈ (Finset.Icc 1 T).filter (fun u => u ∣ p + 1),
      X / (p * ((p + 1) / u)) := by
    refine le_trans (Finset.card_le_card hB2_sub)
      (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun p _ =>
        le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun u _ => ?_)))
    exact le_trans Finset.card_image_le (by simp)
  have hcard_r : (B2.card : ℝ) ≤ ∑ p ∈ P, (X : ℝ) * (T : ℝ) ^ 2 / ((p : ℝ) ^ 2) := by
    have hcard_rc : (B2.card : ℝ) ≤ ∑ p ∈ P,
        ∑ u ∈ (Finset.Icc 1 T).filter (fun u => u ∣ p + 1),
          ((X / (p * ((p + 1) / u)) : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    refine le_trans hcard_rc (Finset.sum_le_sum fun p hp => ?_)
    have hpp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
    have hterm : ∀ u ∈ (Finset.Icc 1 T).filter (fun u => u ∣ p + 1),
        ((X / (p * ((p + 1) / u)) : ℕ) : ℝ) ≤ (X : ℝ) * (u : ℝ) / ((p : ℝ) ^ 2) := by
      intro u hu
      have hu1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
      have hud := (Finset.mem_filter.mp hu).2
      have hdu_eq : u * ((p + 1) / u) = p + 1 := Nat.mul_div_cancel' hud
      have hdu_pos : 0 < (p + 1) / u := by
        rcases Nat.eq_zero_or_pos ((p + 1) / u) with h0 | hpos
        · rw [h0, mul_zero] at hdu_eq; omega
        · exact hpos
      have h1 : ((X / (p * ((p + 1) / u)) : ℕ) : ℝ) ≤
          (X : ℝ) / ((p * ((p + 1) / u) : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self X _
      have h2 : (X : ℝ) / ((p * ((p + 1) / u) : ℕ) : ℝ) =
          (X : ℝ) * (u : ℝ) / ((p : ℝ) * ((p : ℝ) + 1)) := by
        have hdeq : ((p + 1 : ℕ) : ℝ) = (u : ℝ) * (((p + 1) / u : ℕ) : ℝ) := by
          exact_mod_cast hdu_eq.symm
        have hur : (u : ℝ) ≠ 0 := by positivity
        have hpr : (p : ℝ) ≠ 0 := by positivity
        have hdur : (((p + 1) / u : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast at hdeq ⊢
        rw [hdeq]; field_simp
      refine le_trans h1 (h2 ▸ ?_)
      have hpr_pos : (0 : ℝ) < (p : ℝ) := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ (X : ℝ) * (u : ℝ) := by positivity
      nlinarith
    have hsum_u : ∑ u ∈ Finset.Icc 1 T, (u : ℝ) ≤ (T : ℝ) ^ 2 := by
      have h2 : 2 * (∑ u ∈ Finset.Icc 1 T, u) = T * (T + 1) := by
        have hr : ∑ u ∈ Finset.Icc 1 T, u = ∑ u ∈ Finset.range (T + 1), u := by
          rw [Finset.range_eq_Ico, show Finset.Icc 1 T = Finset.Ico 1 (T + 1) from rfl]
          rcases Nat.eq_zero_or_pos T with rfl | hTp
          · simp
          · have hins : Finset.Ico 0 (T + 1) = insert 0 (Finset.Ico 1 (T + 1)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hins, Finset.sum_insert (by simp), zero_add]
        rw [hr, mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]
      have h2r : 2 * (∑ u ∈ Finset.Icc 1 T, (u : ℝ)) = (T : ℝ) * ((T : ℝ) + 1) := by
        have hc : ((2 * ∑ u ∈ Finset.Icc 1 T, u : ℕ) : ℝ) = ((T * (T + 1) : ℕ) : ℝ) :=
          congrArg Nat.cast h2
        push_cast at hc; exact hc
      have hT2 : (2 : ℝ) ≤ (T : ℝ) := by nlinarith
      nlinarith
    calc ∑ u ∈ (Finset.Icc 1 T).filter (fun u => u ∣ p + 1),
            ((X / (p * ((p + 1) / u)) : ℕ) : ℝ)
        ≤ ∑ u ∈ (Finset.Icc 1 T).filter (fun u => u ∣ p + 1),
            (X : ℝ) * (u : ℝ) / ((p : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ ≤ ∑ u ∈ Finset.Icc 1 T, (X : ℝ) * (u : ℝ) / ((p : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
      _ = ((X : ℝ) / ((p : ℝ) ^ 2)) * ∑ u ∈ Finset.Icc 1 T, (u : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
      _ ≤ ((X : ℝ) / ((p : ℝ) ^ 2)) * (T : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_u (by positivity)
      _ = (X : ℝ) * (T : ℝ) ^ 2 / ((p : ℝ) ^ 2) := by ring
  have htail : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / (Y : ℝ) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => by positivity) (sum_inv_sq_tail Y Z (by omega))
  have hT2_le : (T : ℝ) ^ 2 ≤ L ^ 4 := by
    calc (T : ℝ) ^ 2 ≤ (L ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hT_le 2
      _ = L ^ 4 := by ring
  have hY_half : (1 / 2 : ℝ) * L ^ 5 ≤ (Y : ℝ) := by
    have : (200 : ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) hL200 5
    linarith
  calc (B2.card : ℝ)
      ≤ ((X : ℝ) * (T : ℝ) ^ 2) * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) := by
        refine le_trans hcard_r ?_
        rw [Finset.mul_sum]
        exact le_of_eq (Finset.sum_congr rfl fun p _ => by ring)
    _ ≤ ((X : ℝ) * L ^ 4) * (1 / (Y : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT2_le hXpos.le) htail
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ ≤ ((X : ℝ) * L ^ 4) * (1 / ((1 / 2) * L ^ 5)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hY_half)
          (by positivity)
    _ = 2 * (X : ℝ) / L := by
        have hLne : L ≠ 0 := by linarith
        field_simp

private lemma abundancyDomCount_large_bound :
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      (abundancyDomCount X : ℝ) ≤ 8 * (X : ℝ) / Real.log (Real.log (X : ℝ)) := by
  set L₀ : ℝ := Real.exp 60
  set X₀ : ℕ := max 16 (Nat.ceil (Real.exp L₀) + 1)
  refine ⟨X₀, le_max_left _ _, fun X hX => ?_⟩
  have hX_exp : Real.exp L₀ ≤ (X : ℝ) := by
    have h1 : Nat.ceil (Real.exp L₀) ≤ X :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hX)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  set L : ℝ := Real.log (X : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos L₀) hX_exp
  have hX1 : 1 ≤ X := by
    have := le_trans (le_max_left 16 _) hX; omega
  have hL_ge : L₀ ≤ L := by
    dsimp [L]
    rw [← Real.log_exp L₀]
    exact Real.log_le_log (Real.exp_pos L₀) hX_exp
  have hL200 : (200 : ℝ) ≤ L := by
    have he6 : (7 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
    have he60 : Real.exp 60 = (Real.exp 6) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    have h200 : (200 : ℝ) ≤ L₀ := by
      dsimp [L₀]; rw [he60]
      exact le_trans (by norm_num : (200 : ℝ) ≤ 7 ^ 10) (pow_le_pow_left₀ (by norm_num) he6 10)
    exact le_trans h200 hL_ge
  have hlogL_ge : (60 : ℝ) ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos 60) hL_ge
    rwa [Real.log_exp] at h
  have hlogL_pos : 0 < Real.log L := by linarith
  have hlog2_le : Real.log 2 ≤ 3 / 4 := by
    have hc : (2 : ℝ) = (9 / 8) ^ 5 * (2 * (8 / 9) ^ 5) := by norm_num
    have b1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
    have b2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * (8 / 9) ^ 5 by norm_num)
    rw [hc, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num at b1 b2 ⊢
    linarith
  have hlog5_le : Real.log 5 ≤ 7 / 4 := by
    have hc : (5 : ℝ) = 2 * 2 * (5 / 4) := by norm_num
    have b1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
    rw [hc, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hlogL_lt : Real.log L ≤ L / 4 := by
    have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L / 40 by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at hsub
    have hlog40 : Real.log 40 ≤ 4 := by
      have hc : (40 : ℝ) = 5 * 2 ^ 3 := by norm_num
      rw [hc, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num; linarith
    linarith
  have hL_gt_exp : L ^ 6 ≤ Real.exp (L / 5) := by
    have h1 : 6 * Real.log L ≤ L / 5 := by
      have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L / 40 by linarith)
      rw [Real.log_div (by linarith) (by norm_num)] at hsub
      have hlog40 : Real.log 40 ≤ 4 := by
        have hc : (40 : ℝ) = 5 * 2 ^ 3 := by norm_num
        rw [hc, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        norm_num; linarith
      linarith
    have h2 : Real.log (L ^ 6) = 6 * Real.log L := by rw [Real.log_pow]; norm_num
    rw [← Real.exp_log (show (0 : ℝ) < L ^ 6 by positivity), h2]
    exact Real.exp_le_exp.mpr h1
  set Y : ℕ := Nat.floor (L ^ 5)
  set Z : ℕ := Nat.floor (Real.exp (L / 5))
  set T : ℕ := Nat.floor (L ^ 2)
  have hY3 : 3 ≤ Y := Nat.le_floor (by
    have hpow : (200 : ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) hL200 5
    exact le_trans (by norm_num : ((3 : ℕ) : ℝ) ≤ (200 : ℝ) ^ 5) hpow)
  have hY_le : (Y : ℝ) ≤ L ^ 5 := Nat.floor_le (by positivity)
  have hY_gt : L ^ 5 - 1 < (Y : ℝ) := by linarith [Nat.lt_floor_add_one (L ^ 5)]
  have hZ_le : (Z : ℝ) ≤ Real.exp (L / 5) := Nat.floor_le (Real.exp_pos _).le
  have hZ_ge : Real.exp (L / 5) / 2 ≤ (Z : ℝ) := by
    have h1 := Nat.lt_floor_add_one (Real.exp (L / 5))
    have h2 : (4 : ℝ) ≤ Real.exp (L / 5) :=
      le_trans (by linarith [Real.add_one_le_exp (40 : ℝ)])
        (Real.exp_le_exp.mpr (show (40 : ℝ) ≤ L / 5 by linarith))
    linarith
  have hYZ : Y < Z := by
    have hL5_pos : (0 : ℝ) < L ^ 5 := by positivity
    have h56 : L ^ 5 * 200 ≤ L ^ 6 := by
      calc L ^ 5 * 200 ≤ L ^ 5 * L := mul_le_mul_of_nonneg_left hL200 hL5_pos.le
        _ = L ^ 6 := by ring
    exact_mod_cast (show (Y : ℝ) < (Z : ℝ) by linarith)
  set P := (Finset.Icc (Y + 1) Z).filter Nat.Prime
  set B1 := (Finset.Icc 1 X).filter (fun n => (T : ℝ) < (divisorCount n : ℝ))
  set B2 := (Finset.Icc 1 X).filter
    (fun n => ∃ p ∈ P, (p ∣ n ∧ ¬ p ^ 2 ∣ n) ∧ p + 1 ≤ T * Nat.gcd (n / p) (p + 1))
  set B3 := (Finset.Icc 1 X).filter (fun n => ∀ p ∈ P, ¬ (p ∣ n ∧ ¬ p ^ 2 ∣ n))
  have hcover : (Finset.Icc 1 X).filter (fun n => abundancyNum n ≤ divisorCount n) ⊆
      B1 ∪ B2 ∪ B3 := by
    intro n hn
    have hnI := (Finset.mem_filter.mp hn).1
    have hn1 := (Finset.mem_Icc.mp hnI).1
    have hdom := (Finset.mem_filter.mp hn).2
    by_cases h1 : n ∈ B1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    · by_cases h3 : n ∈ B3
      · exact Finset.mem_union_right _ h3
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        have htau_le : divisorCount n ≤ T := by
          simp only [B1, Finset.mem_filter, not_and, not_lt] at h1
          exact_mod_cast h1 hnI
        have hex : ∃ p ∈ P, p ∣ n ∧ ¬ p ^ 2 ∣ n := by
          simp only [B3, Finset.mem_filter] at h3
          by_contra hall
          exact h3 ⟨hnI, fun p hp hpn => hall ⟨p, hp, hpn⟩⟩
        rcases hex with ⟨p, hpP, hpd, hnp2⟩
        have hpp : p.Prime := (Finset.mem_filter.mp hpP).2
        set m := n / p
        have hnm : n = m * p := (Nat.div_mul_cancel hpd).symm
        have hm1 : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with h0 | hmp
          · rw [h0, zero_mul] at hnm; omega
          · exact hmp
        have hnd : ¬ p ∣ m := fun hpm => hnp2 (by
          rcases hpm with ⟨r, hr⟩
          exact ⟨r, by rw [hnm, hr]; ring⟩)
        have hdvd := prime_succ_dvd_abundancyNum_mul_gcd hm1 hpp hnd
        rw [← hnm] at hdvd
        have hpos : 0 < abundancyNum n * Nat.gcd m (p + 1) :=
          Nat.mul_pos (abundancyNum_pos hn1) (Nat.gcd_pos_of_pos_right _ (by omega))
        have hle := le_trans (Nat.le_of_dvd hpos hdvd)
          (Nat.mul_le_mul_right _ (le_trans hdom htau_le))
        exact Finset.mem_filter.mpr ⟨hnI, p, hpP, ⟨hpd, hnp2⟩, hle⟩
  have hB1_bound : (B1.card : ℝ) ≤ 3 * (X : ℝ) / L := by
    have hmarkov : (B1.card : ℝ) * (T : ℝ) ≤ ∑ n ∈ Finset.Icc 1 X, (divisorCount n : ℝ) := by
      calc (B1.card : ℝ) * (T : ℝ) = ∑ _n ∈ B1, (T : ℝ) := by simp
        _ ≤ ∑ n ∈ B1, (divisorCount n : ℝ) :=
            Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2.le
        _ ≤ ∑ n ∈ Finset.Icc 1 X, (divisorCount n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by positivity
    have hsum := sum_divisorCount_le X hX1
    have hT_ge : (2 / 3 : ℝ) * L ^ 2 ≤ (T : ℝ) := by
      have : L ^ 2 - 1 < (T : ℝ) := by linarith [Nat.lt_floor_add_one (L ^ 2)]
      nlinarith
    have h1 : (B1.card : ℝ) * ((2 / 3) * L ^ 2) ≤ (X : ℝ) * (2 * L) := by
      have hbc : (0 : ℝ) ≤ (B1.card : ℝ) := by positivity
      calc (B1.card : ℝ) * ((2 / 3) * L ^ 2) ≤ (B1.card : ℝ) * (T : ℝ) :=
            mul_le_mul_of_nonneg_left hT_ge hbc
        _ ≤ (X : ℝ) * (L + 1) := le_trans hmarkov hsum
        _ ≤ (X : ℝ) * (2 * L) := mul_le_mul_of_nonneg_left (by linarith) hXpos.le
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hB2_bound : (B2.card : ℝ) ≤ 2 * (X : ℝ) / L :=
    abundancyDom_b2_bound X Y Z T L hXpos hL200 hY3 hY_gt
      (Nat.floor_le (by positivity)) (by linarith [Nat.lt_floor_add_one (L ^ 2)])
  have hB3_bound : (B3.card : ℝ) ≤ 6 * (X : ℝ) / Real.log L := by
    set S : ℝ := ∑ p ∈ P, ((1 : ℝ) / (p : ℝ) - (1 : ℝ) / ((p : ℝ) ^ 2))
    have hsplit : (Finset.range (Z + 1)).filter Nat.Prime =
        ((Finset.range (Y + 1)).filter Nat.Prime) ∪ P := by
      ext p
      simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨hpZ, hpp⟩
        by_cases hpY : p < Y + 1
        · exact Or.inl ⟨hpY, hpp⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, hpp⟩
      · rintro (⟨hpY, hpp⟩ | ⟨⟨_, hpZ⟩, hpp⟩)
        · exact ⟨by omega, hpp⟩
        · exact ⟨by omega, hpp⟩
    have hdisj : Disjoint ((Finset.range (Y + 1)).filter Nat.Prime) P := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hp1).1
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
      omega
    have hsum_eq : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) =
        ∑ p ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
          ∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      rw [hsplit, Finset.sum_union hdisj]; ring
    have hmZ : Real.log L - 5 ≤
        ∑ p ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      have hml := mertens_lower Z (by omega)
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp_le : Real.exp (L / 6) ≤ (Z : ℝ) := by
        have h1 : Real.exp (L / 6) * 2 ≤ Real.exp (L / 5) := by
          calc Real.exp (L / 6) * 2 ≤ Real.exp (L / 6) * Real.exp 1 :=
                mul_le_mul_of_nonneg_left he1 (Real.exp_pos _).le
            _ = Real.exp (L / 6 + 1) := (Real.exp_add _ _).symm
            _ ≤ Real.exp (L / 5) := Real.exp_le_exp.mpr (by linarith)
        linarith
      have hlogZ : L / 6 ≤ Real.log (Z : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos _) hexp_le
        rwa [Real.log_exp] at h
      have hllZ : Real.log (L / 6) ≤ Real.log (Real.log (Z : ℝ)) :=
        Real.log_le_log (by linarith) hlogZ
      rw [Real.log_div (by linarith) (by norm_num)] at hllZ
      have hlog6 : Real.log 6 ≤ 3 := by
        have hc : (6 : ℝ) = 2 * 2 * (3 / 2) := by norm_num
        rw [hc, Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num)]
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)]
      linarith
    have hmY : ∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log L / 4 + 15 := by
      have hmu := mertens_upper Y hY3
      have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
      have hlogY : Real.log (Y : ℝ) ≤ 5 * Real.log L := by
        have h := Real.log_le_log hYpos hY_le
        rw [Real.log_pow] at h; norm_num at h; exact h
      have hlogY_pos : 0 < Real.log (Y : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
      have hllY : Real.log (Real.log (Y : ℝ)) ≤ Real.log 5 + Real.log (Real.log L) := by
        have h := Real.log_le_log hlogY_pos hlogY
        rwa [Real.log_mul (by norm_num) hlogL_pos.ne'] at h
      have hllL : Real.log (Real.log L) ≤ Real.log L / 4 + 1 := by
        have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log L / 4 by linarith)
        rw [Real.log_div hlogL_pos.ne' (by norm_num)] at hsub
        have hlog4 : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
          linarith
        linarith
      linarith
    have hsqP : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 := by
      have hsub : P ⊆ (Finset.range (Z + 1)).filter Nat.Prime := by
        rw [hsplit]; exact Finset.subset_union_right
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
        (sum_primes_inv_sq_le_one Z)
    have hS_ge : Real.log L / 3 ≤ S := by
      have hS_eq : S = ∑ p ∈ P, (1 : ℝ) / (p : ℝ) - ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) :=
        Finset.sum_sub_distrib _ _
      linarith
    have hS_pos : 0 < S := by linarith
    have htk := turan_kubilius_no_exact_prime X Y Z hX1 hS_pos
    have hPcard : (P.card : ℝ) ≤ Real.exp (L / 5) := by
      have hsub : P ⊆ Finset.Icc 1 Z := fun p hp => by
        have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩
      have hcn : P.card ≤ Z := by simpa using Finset.card_le_card hsub
      exact le_trans (by exact_mod_cast hcn) hZ_le
    have hS_le : S ≤ Real.exp (L / 5) := by
      refine le_trans ?_ hPcard
      calc S ≤ ∑ _p ∈ P, (1 : ℝ) := Finset.sum_le_sum fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
            have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            have h2 : (0 : ℝ) ≤ (1 : ℝ) / ((p : ℝ) ^ 2) := by positivity
            linarith
        _ = (P.card : ℝ) := by simp
    have herr : (P.card : ℝ) * (1 + 2 * S + 2 * (P.card : ℝ)) ≤ (X : ℝ) * S := by
      have he_ge1 : (1 : ℝ) ≤ Real.exp (L / 5) :=
        Real.one_le_exp (by linarith)
      have h1 : (P.card : ℝ) * (1 + 2 * S + 2 * (P.card : ℝ)) ≤
          Real.exp (L / 5) * (5 * Real.exp (L / 5)) :=
        mul_le_mul hPcard (by linarith) (by positivity) (Real.exp_pos _).le
      have h2 : Real.exp (L / 5) * (5 * Real.exp (L / 5)) = 5 * Real.exp (2 * L / 5) := by
        have : Real.exp (L / 5) * Real.exp (L / 5) = Real.exp (2 * L / 5) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      have h3 : Real.exp (2 * L / 5) ≤ (X : ℝ) := by
        rw [← Real.exp_log hXpos]
        exact Real.exp_le_exp.mpr (by linarith)
      have hS5 : (5 : ℝ) ≤ S := by linarith
      calc (P.card : ℝ) * (1 + 2 * S + 2 * (P.card : ℝ))
          ≤ 5 * Real.exp (2 * L / 5) := by linarith
        _ ≤ 5 * (X : ℝ) := mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ ≤ (X : ℝ) * S := by nlinarith
    calc (B3.card : ℝ)
        ≤ ((X : ℝ) * S + (P.card : ℝ) * (1 + 2 * S + 2 * (P.card : ℝ))) / (S ^ 2) := htk
      _ ≤ (2 * (X : ℝ) * S) / (S ^ 2) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * (X : ℝ) / S := by
          have hSne : S ≠ 0 := hS_pos.ne'
          field_simp
      _ ≤ 2 * (X : ℝ) / (Real.log L / 3) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hS_ge
      _ = 6 * (X : ℝ) / Real.log L := by ring
  have hcard_tot : (abundancyDomCount X : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by
    have hn : abundancyDomCount X ≤ B1.card + B2.card + B3.card :=
      le_trans (Finset.card_le_card hcover)
        (le_trans (Finset.card_union_le (B1 ∪ B2) B3)
          (Nat.add_le_add_right (Finset.card_union_le B1 B2) B3.card))
    exact_mod_cast hn
  have h12 : 5 * (X : ℝ) / L ≤ 2 * (X : ℝ) / Real.log L := by
    rw [div_le_div_iff₀ (by linarith) hlogL_pos]
    nlinarith
  calc (abundancyDomCount X : ℝ)
      ≤ 3 * (X : ℝ) / L + 2 * (X : ℝ) / L + 6 * (X : ℝ) / Real.log L := by linarith
    _ = 5 * (X : ℝ) / L + 6 * (X : ℝ) / Real.log L := by ring
    _ ≤ 2 * (X : ℝ) / Real.log L + 6 * (X : ℝ) / Real.log L := by linarith
    _ = 8 * (X : ℝ) / Real.log (Real.log (X : ℝ)) := by dsimp [L]; ring

private lemma log_log_pos_of_ge_sixteen {X : ℕ} (hX : 16 ≤ X) :
    0 < Real.log (Real.log (X : ℝ)) := by
  have he1 : Real.exp 1 ≤ 4 := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have hm : Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have heh : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
    have hsq : Real.exp 1 = (Real.exp (1 / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hsq]
    exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le heh 2) (by norm_num)
  have hXgt : Real.exp 1 < (X : ℝ) :=
    lt_of_le_of_lt he1 (by exact_mod_cast (show 4 < X by omega))
  have hlog_gt1 : 1 < Real.log (X : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hXgt
  exact Real.log_pos hlog_gt1

/-- Exact-prime divisibility law `p + 1 ∣ num(m p) · gcd(m, p + 1)`, exact correspondence of
`a388277Count X` with `{k ≤ X : IsA388277 k}`, unconditional quantitative upper bound
`O(X / log log X)` for all `X ≥ 16`, and asymptotic natural density zero for both
abundancy-dominated integers (`num(σ(n) / n) ≤ τ(n)`, OEIS A388268) and OEIS A388277. -/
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
  have hmem : ∀ X k : ℕ, (k ≤ X ∧ IsA388277 k) ↔
      k ∈ (Finset.Icc 1 X).filter
        (fun k => k % 2 = 1 ∧ abundancyNum (2 * k) ≤ divisorCount (2 * k)) := by
    intro X k
    simp only [IsA388277, Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff]
    constructor
    · rintro ⟨hkX, hko, hdom⟩; exact ⟨⟨by omega, hkX⟩, hko, hdom⟩
    · rintro ⟨⟨_, hkX⟩, hko, hdom⟩; exact ⟨hkX, hko, hdom⟩
  have ha_le_dom : ∀ X : ℕ, a388277Count X ≤ abundancyDomCount (2 * X) := by
    intro X
    dsimp [a388277Count, abundancyDomCount]
    refine Finset.card_le_card_of_injOn (fun k => 2 * k) ?_ ?_
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkI, _, hdom⟩
      have hk1 := (Finset.mem_Icc.mp hkI).1
      have hkX := (Finset.mem_Icc.mp hkI).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨show 1 ≤ 2 * k by omega, show 2 * k ≤ 2 * X by omega⟩, hdom⟩
    · intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) hab
  rcases abundancyDomCount_large_bound with ⟨X₀, hX₀16, hlarge⟩
  set C₀ : ℝ := max 8 (Real.log (Real.log (X₀ : ℝ)))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8) (le_max_left _ _)
  have hdom_all : ∀ X : ℕ, 16 ≤ X →
      (abundancyDomCount X : ℝ) ≤ C₀ * (X : ℝ) / Real.log (Real.log (X : ℝ)) := by
    intro X hX
    have hll_pos : 0 < Real.log (Real.log (X : ℝ)) := log_log_pos_of_ge_sixteen hX
    by_cases hbig : X₀ ≤ X
    · exact le_trans (hlarge X hbig)
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hll_pos.le)
    · have hleX₀ : X ≤ X₀ := by omega
      have hcnt : (abundancyDomCount X : ℝ) ≤ (X : ℝ) := by
        have hn : abundancyDomCount X ≤ X := by
          dsimp [abundancyDomCount]
          exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
        exact_mod_cast hn
      have hll_le : Real.log (Real.log (X : ℝ)) ≤ C₀ := by
        have hlogX_pos : 0 < Real.log (X : ℝ) :=
          Real.log_pos (by exact_mod_cast (show 1 < X by omega))
        have h1 : Real.log (X : ℝ) ≤ Real.log (X₀ : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) (by exact_mod_cast hleX₀)
        exact le_trans (Real.log_le_log hlogX_pos h1) (le_max_right _ _)
      rw [le_div_iff₀ hll_pos]
      calc (abundancyDomCount X : ℝ) * Real.log (Real.log (X : ℝ))
          ≤ (X : ℝ) * C₀ := mul_le_mul hcnt hll_le hll_pos.le (by positivity)
        _ = C₀ * (X : ℝ) := mul_comm _ _
  set C : ℝ := 2 * C₀
  have hC_pos : 0 < C := by positivity
  have hboth : ∀ X : ℕ, 16 ≤ X →
      (abundancyDomCount X : ℝ) ≤ C * (X : ℝ) / Real.log (Real.log (X : ℝ)) ∧
      (a388277Count X : ℝ) ≤ C * (X : ℝ) / Real.log (Real.log (X : ℝ)) := by
    intro X hX
    have hll_pos : 0 < Real.log (Real.log (X : ℝ)) := log_log_pos_of_ge_sixteen hX
    refine ⟨?_, ?_⟩
    · exact le_trans (hdom_all X hX)
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)) hll_pos.le)
    · have h2X : 16 ≤ 2 * X := by omega
      have hll_mono : Real.log (Real.log (X : ℝ)) ≤ Real.log (Real.log ((2 * X : ℕ) : ℝ)) := by
        have hlogX_pos : 0 < Real.log (X : ℝ) :=
          Real.log_pos (by exact_mod_cast (show 1 < X by omega))
        have h1 : Real.log (X : ℝ) ≤ Real.log ((2 * X : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < X by omega))
            (by exact_mod_cast (show X ≤ 2 * X by omega))
        exact Real.log_le_log hlogX_pos h1
      calc (a388277Count X : ℝ)
          ≤ (abundancyDomCount (2 * X) : ℝ) := by exact_mod_cast ha_le_dom X
        _ ≤ C₀ * ((2 * X : ℕ) : ℝ) / Real.log (Real.log ((2 * X : ℕ) : ℝ)) :=
            hdom_all (2 * X) h2X
        _ = C * (X : ℝ) / Real.log (Real.log ((2 * X : ℕ) : ℝ)) := by
            dsimp [C]; push_cast; ring
        _ ≤ C * (X : ℝ) / Real.log (Real.log (X : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) hll_pos hll_mono
  have htend_bound : Filter.Tendsto (fun X : ℕ => C / Real.log (Real.log (X : ℝ)))
      Filter.atTop (nhds 0) := by
    have hll : Filter.Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ)))
        Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := C)).mul hll.inv_tendsto_atTop
  have htend_dom : Filter.Tendsto (fun X : ℕ => (abundancyDomCount X : ℝ) / (X : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ htend_bound
    refine Filter.eventually_atTop.mpr ⟨16, fun X hX => ?_⟩
    have hXne : (X : ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
    have h1 := (hboth X hX).1
    calc (abundancyDomCount X : ℝ) / (X : ℝ)
        ≤ (C * (X : ℝ) / Real.log (Real.log (X : ℝ))) / (X : ℝ) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = C / Real.log (Real.log (X : ℝ)) := by field_simp
  have htend_a : Filter.Tendsto (fun X : ℕ => (a388277Count X : ℝ) / (X : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ htend_bound
    refine Filter.eventually_atTop.mpr ⟨16, fun X hX => ?_⟩
    have hXne : (X : ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
    have h2 := (hboth X hX).2
    calc (a388277Count X : ℝ) / (X : ℝ)
        ≤ (C * (X : ℝ) / Real.log (Real.log (X : ℝ))) / (X : ℝ) :=
          div_le_div_of_nonneg_right h2 (by positivity)
      _ = C / Real.log (Real.log (X : ℝ)) := by field_simp
  exact ⟨fun _ _ hm hp hnd => prime_succ_dvd_abundancyNum_mul_gcd hm hp hnd,
    hmem, ⟨C, hC_pos, hboth⟩, htend_dom, htend_a⟩

end OeisA388277

end
