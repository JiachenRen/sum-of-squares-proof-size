# Lean verification for Sum-of-Squares Proof Size for Arbitrary Truth Tables

[Manuscript](circuit-proof-size.tex) · [Verification log](verification.txt) · [Build and kernel replay](verify.py)

## What the main result says

Choose any positive input length, any integer $r\ge 65536$, any subset of the input rows and any target truth table. If the gate budget pays for the construction, a refutation using $H$ monomials in its multipliers and square roots satisfies

$$2^{\lfloor r/1024\rfloor}< H^{32}.$$

This is a finite bound with no input distribution. The output is a lower bound **if a refutation exists**. For a circuit fitting the selected rows the equations have a solution. No explicit circuit lower bound for a particular function follows.

### Which results have a circuit hypothesis?

The four results below are in `Pub49.Fast`. Write $\ell(t)=1+\lfloor\log_2 t\rfloor$ for positive integers. All logarithms in the costs and exponents below are binary. The function $\exp$ uses base $e$.

| Result | Sufficient gate budget or conclusion | External circuit hypothesis |
|---|---|---|
| [`unconditional`](Pub49Sharp.lean) | $s\ge 16\,000\,000\,r(n\ell(2r))^2$ gives the finite bound above. | None. [`elementary`](Pub49Elementary.lean) builds all product bits in at most $20t^2$ gates. |
| [`near_exponential`](Pub49Near.lean) | For every real $0<\epsilon<1$ some positive integer $a$ works for all sufficiently large $s$ and all $1\le n$ with $n^a\le s$. Then $H\ge\exp((\ln 2/131072)s^{1-\epsilon})$. | None. The proof uses the elementary circuit. |
| [`paper_bound`](Pub49Paper.lean) | With $B=n\log(2r)$ and $s\ge K rB\log(2B)\log\log(4B)$, $H\ge 2^{\lfloor r/1024\rfloor/32}$. | [`FastProduct k`](Pub49Product.lean), with $K=18(200000(k+1)+17000)$. |
| [`fixed_power`](Pub49Polynomial.lean) | For each real $k>1$ and $s=\lceil n^k\rceil$ there is a $c>0$ such that $H\ge\exp(c n^{k-1}/((\log n)^2\log\log n))$ for all sufficiently large $n$. | `FastProduct m` for a fixed constant $m$ independent of $k,n$. |

[`Exponential`](Pub49Exponential.lean) quantifies over the row set, table, equations and refutation after choosing the threshold and constant. [`compare_cost`](Pub49Paper.lean) bounds the rounded integer cost by 18 times the real cost. [`poly_cost` and `low_overhead`](Pub49Scale.lean) justify the fixed-power substitution. Lean checks the floors, ceilings and growth estimates. The displayed sufficient constants prioritize transparent proofs over tightness.

The more directly reusable [`Pub49.all_tables`](Pub49Lower.lean) takes an ordinary circuit with $C$ gates, $d=16(n+1)$ sections and $m\ge64r$ addresses in each section. The exact sufficient budget in Lean is

$$C + 2\big(d(2m+7)+1\big)+1.$$

There is no assumed expander, error bound, sign assignment, successful restriction or proof obstruction in the generator input. The estimated failure probability and every wire condition are derived after the proof's products are fixed. The generator only sees the primary input bits and seed. It has no access to the target, proof, memory slots or freezing coins.

## How to inspect the argument

| Manuscript | Lean declarations and files | Check |
|---|---|---|
| §2, size and literals | [`Refutation`, `Refutation.obstruction`](Pub49SOS.lean), [`discard_repeats`, `written_bound`](Pub49Syntax.lean) | Arbitrary real coefficients, complemented literals and arbitrary finite products. Evaluation is on the entire Boolean cube. Collecting repeated factors and adding coefficients never increases the written size. |
| §2, encoding | [`Var`, `Equation`, `every_wire`, `every_equation`](Pub49Table.lean), [selector and link equations](Pub49Sources.lean) | One layout is shared by all rows. The wiring rule permits every equation vanishing on all legal routings even before checking operation outputs. The listed selector, exclusion, first-gate and link polynomials are each admitted by this stronger rule. The operation factors use the three actual gate polynomials. |
| §3, parity | [`Uses.low`, `phi_ch`](Pub49Cube.lean), [`Expansion.chain`, `Expansion.gram`](Pub49Moments.lean), [`Expansion.psd`, `Expansion.annihilate`](Pub49Positive.lean) | A signed linear functional is defined on all Boolean functions by character averaging. Short witnesses compose, the resulting blocks are sums of outer products and the equations vanish against every allowed multiplier. Positivity is required only on the bounded space. |
| §4, arithmetic | [`binary_exists`, `quotient_digit`](Pub49Binary.lean), [`embed`](Pub49Prog.lean), [`field_step`](Pub49Product.lean), [`elementary`](Pub49Elementary.lean) | Finite field coordinates, monic reduction, ordinary gate composition and both multiplication budgets. |
| §4, sampling | [`sampled`, `encode_inj`, `interpolate`](Pub49Sample.lean), [`uniform_sample`, `block_laws`](Pub49Uniform.lean), [`decode`](Pub49Decode.lean), [`sampler`](Pub49Sampler.lean), [costs](Pub49Cost.lean) | Padding, Horner evaluation, interpolation, the seed distribution, disjoint output bits and shared address decoding. |
| §4, circuit | [`Generator`, `compile`](Pub49Generator.lean), [`Step`, `Tape`](Pub49Gates.lean), [`lookupBuild`, `leafBuild`](Pub49Lookup.lean), [`joint`, `miss_cost`](Pub49Parity.lean), [`xorBuild`, `guardBuild`, `finish`](Pub49Guard.lean) | The gate positions are fixed before sampling. Every incoming wire inherits the exposure of its source. Each intermediate gate of the XOR implementation is checked. Both copies use the same addresses. Only the active final AND can have a discrepancy. |
| §5, expansion | [finite probability](Pub49Chance.lean), [`thin_moment`, `scatter_step`](Pub49Freeze.lean), [`AddressLaw.estimate`](Pub49Address.lean), [`count_union`, `slack`](Pub49Budget.lean) | A finite averaging argument proves the expansion required in Lemma 3. The calculation below gives the difference from the paper. |
| §5, simultaneous restriction | [`cover_exists`, `restriction_bound`](Pub49Exposure.lean), [`simultaneous`, `size_bound`](Pub49Restriction.lean) | One test per involved row is selected before drawing the seed. One contradictory frozen value per slot is selected after the seed. Neither event is conditioned on successful expansion. A union bound covers all products simultaneously. |
| §2, positive functional and reuse | [`common_functional`](Pub49Common.lean), [`Derived`, `no_reuse`](Pub49Reuse.lean) | The same functional handles the full span of the chosen products times extra products of up to $L$ literals. The reuse rule allows any finite number of steps within this fixed space. New extension variables are outside the result. |
| §6, verification | [`Check.gram_zero_iff`, `Check.interpolate`](Pub49Identity.lean), [`Check.four_eval`, `Check.factors_eval`](Pub49Penalty.lean), [`Check.validity_iff_unsat`, `Check.written_factors`](Pub49Reduction.lean) | Exact rational identities for all inputs. The unary check starts with the distributed residual. The two-bit reduction includes the gates, acceptance bit, Lagrange polynomial, explicit factors and repeated copies of the multiplier. |

### Expansion by averaging

For a set of $u\le r$ rows put $N=du$. Before freezing, let $A$ be the current symmetric difference of the slots exposed so far. In the next section at most $u$ addresses can already belong to $A$. A fresh uniform address therefore has collision probability at most $1/64$. The potential $8^{-|A|}$ is multiplied by $1/8$ for a new slot and by $8$ for a collision. The expected multiplier is at most $1/8+8/64=1/4$. The restriction to $u$ rows has exactly the uniform distribution needed for this resampling.

Each slot freezes to each of the two values with probability $1/128$. If $A'$ denotes the slots of $A$ still live, independence gives

$$\mathbb{E}[9^{-|A'|}\mid A] = (2/128 + 126/(128\cdot 9))^{|A|}=8^{-|A|}.$$

Consequently $\Pr(2|A'|<N)\le (3/4)^N$. This is a different finite estimate from the one in the manuscript and suffices for the same global bound of $1/8$. With $L=\lfloor r/1024\rfloor\ge64$, Lean checks the two additional failure terms and strict total slack.

### Concrete correspondence and external mathematics

The source uses zero-based gate numbers. The first gate in the article is gate zero in Lean. A slot variable can be installed directly as a constant-port bit, with the same live variable substituted for each occurrence. Repeated uses agree because the substitution is a function on the cube. This removes the separate copy gates. The formal circuit selects by one-hot addresses using a chain of OR gates, computes the two lookups separately and uses a left-associated parity tree. In the paper the selector is a multiplexer tree and lookups can be shared. These are different legal witnesses for the same circuit equations. All added gates are charged. There is no depth constraint. Padding goes before the last OR.

[`hash_circuits`](Pub49Sharp.lean) proves the former premise of [`Pub49.theorem_one`](Pub49Theorem.lean). The only remaining input for the sharp cost, `FastProduct k`, specifies the $2t$ product coefficients of two length-$t$ polynomials over $\mathbb F_2$ for all $t>0$. The inputs are the coefficient bits. The output circuit uses at most $k t\ell(2t)\ell(\ell(4t))$ AND, OR and NOT gates with fixed wiring and constants. Its seed type is the singleton `Unit`. Cantor and Kaltofen's arithmetic operations over this field can be charged one AND for multiplication and at most four gates for addition or subtraction. Passing from their asymptotic arithmetic theorem to this Boolean circuit input is the external step. No assumption about a field extension, sampling, a target table or a proof occurs in that input. The axiom audit checks dependencies of proofs. Explicit hypotheses must also be read in the printed theorem types.

For a degree-$b$ monic modulus $M$ set $U=\lfloor X^{2b}/M\rfloor$, where the floor is the polynomial quotient. If $P$ has degree less than $2b$ and $Q=\lfloor P/M\rfloor$, then $PU-QX^{2b}=(P\bmod M)U-Q(X^{2b}\bmod M)$ has degree less than $2b$. The high coefficients of $PU$ give $Q$. This version of reciprocal reduction replaces the reversal in \u00a74. Each Horner step costs three length-$2b$ products for $P,PU,MQ$ and at most $8b$ gates to recover the remainder and add the next coefficient.

The circuit uses $d=16(n+1)$, $w=\ell(64r)$, $m=2^w$ and $b=dw+1+d\ge n$. This choice rounds a power of two up once more when $64r$ is already a power of two. Lean proves $64r\le m\le128r$. A bijection sends $rb$ uniform seed bits to the $r$ coefficients. For any set of at most $r$ distinct inputs, interpolation produces a coefficient translation for any desired local output translation. Averaging over those translations proves the uniform law, including the empty set. Splitting the coordinates gives addresses and control and dummy bits. A decoder reuses the previously computed shorter words and costs at most $3(m-1)$ gates per section. The circuit uses only the input bits and seed-dependent constants. The constructions are nonuniform.

The identity reduction encodes OR by complementing all three bits, NOT by an AND with one, and acceptance by forcing one final bit to one. With $k$ gate constraints plus the final test it writes $(k+1)(3(k+1)+1)13(k+1)$ affine factors counting every multiplier copy. The formal proof covers the logical equivalence and this count. Parsing an arbitrary sparse instance, distributing unary terms, polynomial bit lengths, Turing-machine running times and the standard complexity classification of circuit unsatisfiability are outside the Lean model. The later uniform-program results and the optional used-row refinement in the research notes are also outside this supplement.

## Reproduction

Use Lean 4.12.0 and a built mathlib4 tree for that release, with Python 3.9 or later. In the workspace run

```text
python -B -X utf8 outputs/circuit-proof-size/verify.py
```

Paths can be overridden with `--lean`, `--mathlib` and `--replay`. The last points to the shared [kernel replay driver](../carry-scaling-audit/Replay.lean). No other local proof objects are imported. The verifier compiles every module in an empty temporary directory, prints theorem types and key definitions, rejects local axioms and unexpected transitive assumptions, then replays all local declarations over only the external imports. Lean also records unsafe runtime placeholders for specialized executable code. The audit counts them separately, rejects safe axiom declarations in all local modules and checks the complete theorem dependency closure. No proof may use a runtime placeholder. The reported theorem count includes compiler-generated declarations. It is not a count of mathematical discoveries.

## Sources checked on 15 December 2026

The literature comparison used arXiv, Dagstuhl and author-hosted papers. Searches included “sum of squares MCSP circuit size every truth table Austrin Risse”, “Lean Boolean Fourier expansion parity pseudoexpectation”, “k-wise independent hash functions polynomial finite field” and “Cantor Kaltofen fast multiplication arbitrary algebras”. [Austrin and Risse, full version v1](https://arxiv.org/pdf/2311.12994v1) give the size convention in Definition 2.7, the encoding in §2.3 and the earlier scope in Theorems 1.1 and 1.3 and §7. [Vadhan, Construction 3.32 and Proposition 3.33](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf#page=75) give the polynomial family and its independence. [Cantor and Kaltofen, main theorem on PDF page 8](https://kaltofen.math.ncsu.edu/bibliography/91/CaKa91.pdf#page=8) give the polynomial multiplication cost. The Boolean specialization for the sharp cost is described above.

A follow-up search on 15 December 2026 used “Lean formalized finite field fast multiplication polynomial Cantor Kaltofen circuits”, “r-wise independent hash family Vandermonde interpolation Lean” and “polynomial Barrett reciprocal reduction GF(2)” on the web, arXiv and GitHub. The [polynomial Barrett identity](https://www.corsix.org/content/barrett-reduction-polynomials) suggested the direct high-coefficient check. The [division-free arithmetic library](https://github.com/Hugin-Hilbert/division-free-arithmetic-lean) uses Lean 4.32.0. Its [`fastFullMultiplier_correct`](https://github.com/Hugin-Hilbert/division-free-arithmetic-lean/blob/main/DivisionFree/Polynomial/FastMultiplication.lean#L22-L27) concerns all commutative rings. Its [cost bounds](https://github.com/Hugin-Hilbert/division-free-arithmetic-lean/blob/main/DivisionFree/Polynomial/CantorFullBounds.lean#L92-L120) count arithmetic operations. The comparison covers those statements. The 4.12.0 replay excludes that library. The elementary implementation avoids a cross-version dependency for the near-exponential conclusion.

Independent review of the model correspondence and a novelty review remain open. No priority conclusion follows from a search or a kernel check.
