# Counterexamples, Diophantine Classification, and Quantitative Density Zero for OEIS A388277

Lean 4 formalization and companion AMS LaTeX paper disproving the conjecture posed by Antti Karttunen in [OEIS A388277](https://oeis.org/A388277) (sequence authored September 21, 2025; conjecture November 30, 2026) that every odd integer $k$ satisfying $\tau(2k) \ge \mathrm{num}(2k)$ — where $\tau = \mathrm{A000005}$ is the divisor-counting function and $\mathrm{num}(n) = \sigma(n) / \gcd(n, \sigma(n)) = \mathrm{A017665}$ is the reduced abundancy numerator — is divisible by $3$, and establishing the Diophantine and analytic structure of OEIS A388277 and A388268.

## Main Formalized Results

All public declarations live in namespace `OeisA388277` in `OeisA388277.lean` and depend only on `[propext, Classical.choice, Quot.sound]`:

- `abundancyNum_rat_and_a388277_iff`: exact agreement of `abundancyNum` and `abundancyDen` with the reduced rational numerator and denominator of $\sigma(n) / n$, together with equivalent characterizations of `IsA388277`.
- `two_three_closed_crystal_and_extensions`, `crystal_counterexamples_complete`, `not_all_a388277_dvd_three`: $\{2, 3\}$-closed abundancy crystal calculus, spare-denominator prime extension law, and explicit counterexamples coprime to $6$ in both residue classes $1$ and $5 \pmod 6$: the $12$-prime $35$-digit crystal $k_0 = 13251004376149173877215157354043875 \equiv 1 \pmod 6$ ($\tau(2 k_0) / \mathrm{num}(2 k_0) = 7 / 2$, also in A388269 with $\tau(k_0) / \mathrm{num}(k_0) = 21 / 8$), five $13$-prime extensions $k_0 q$ ($q \in \{41, 173, 811, 1051, 1217\}$), an independent $15$-prime $46$-digit crystal $k_1 \in \mathrm{A388277} \setminus \mathrm{A388269}$, and a $21$-prime $78$-digit crystal $k_2 \equiv 5 \pmod 6$ with $\tau(2 k_2) / \mathrm{num}(2 k_2) = 245 / 24 > 10$.
- `a388277_squarefree_and_prime_pow_iff`, `a388277_three_dvd_biprime_iff`, `a388277_non3_biprime_obstructions`: $k = 3$ is the unique squarefree and unique prime-power term of A388277; $\{117, 135\}$ are the unique $3$-divisible biprimes in A388277; and no $p q^b$, $p^a q$, or $p^2 q^b$ ($5 \le p < q$ prime, $a, b \ge 1$) lies in A388277.
- `divisorSum_prime_pow_factorization_bound`, `abundancyDom_and_a388277_s_unit_finite`: universal valuation bound $q^{v_q(\sigma(p^e))} \le \max(p + 1, p^{q-1})(e + 1)$ for distinct primes $p \ne q$, effective $S$-unit finiteness for A388268 and A388277, and infinitude of prime divisors across every infinite subset of A388277.
- `odd_abundancyDom_doubling_transfer`: exact four-branch characterization of when an odd term of A388269 belongs to A388277.
- `abundancyDom_and_a388277_density_zero`: elementary Mertens and Turan–Kubilius sieve proving $|\mathrm{A388268} \cap [1, X]| \le C X / \log \log X$ and $|\mathrm{A388277} \cap [1, X]| \le C X / \log \log X$ for all $X \ge 16$, hence asymptotic natural density zero for both sequences.

## Repository Layout

- `OeisA388277.lean` — complete, self-contained Lean 4 development (11 public definitions and 11 public theorems).
- `Challenge.lean`, `Solution.lean`, `comparator.json` — statement-only specification, solution wrapper, and `comparator` configuration.
- `paper/oeis_a388277.tex`, `paper/oeis_a388277.pdf` — 16-page companion AMS LaTeX paper.
- `formalization.yaml` — `v0.4` formalization metadata.

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License 2.0](LICENSE).
