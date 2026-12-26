# Exact order gaps and rounded lengths from wire prices in arithmetic tensor geometry

Stephanie Alexander

Two successive substitutions give words $x$ and $y$. Put them together as $xy$ or $yx$. A statistic built from six distances can distinguish the two orders at every tick, even when rounding it gives exactly the same integer for both. For the Padovan substitution, the ratio between successive differences is the **plastic number**. The same ratio can be measured independently from the prices of distributing a bit at three sites.

[Six statements](Challenge.lean) · [Proofs](Solution.lean) · [Illustrated note](paper/Padovan_Wire_Prices.pdf) · [Reproducible example](examples/orders.py) · [Checks](verification/README.md)

## One example

Take $0\mapsto 1$, $1\mapsto 2$, $2\mapsto 01$ and start with the single letter 0. At tick 12 the later word has 28 letters. The statistic gives 27.896615 on the first concatenation and 27.828138 on the other (values displayed to six decimals). Both round to 28. The difference is still positive.

| Tick | Later length | Reading on xy minus length | Reading on yx minus length | Difference |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 0 | −2 | 2 |
| 12 | 28 | −0.103385 | −0.171862 | 0.068478 |
| 20 | 265 | −0.022944 | −0.030164 | 0.007220 |
| 88 | 53,406,819,691 | +0.000002122853 | +0.000002122818 | 3.58236 × 10⁻¹¹ |

The table uses the witness in the proof guide. The [example output](examples/orders.txt) was computed using integer coefficients modulo the cubic and rational intervals for the real root. The theorems below cover all qualifying assignments and all legal inputs, with the explicit nonempty restriction for strict order.

## The language

Fix an integer d ≥ 2. The substitution S sends i to i+1 for i < d−1 and sends the last letter to 01. The tiles Wᵢ start as the d one-letter words in order and satisfy W(n+d) = W(n) W(n+1). Equivalently Wᵢ = Sⁱ(0). A legal input w is any contiguous factor of any tile, including the empty word. Replacing each letter i of w by Wₙ₊ᵢ gives Sⁿ(w). Letters outside the alphabet are immaterial. At tick n display the integer Fₙ(w) = |Sⁿ⁺¹(w)|.

## Prediction

**PadovanPrices.prediction_degrees.** There exists one tick a such that for every two legal inputs x and y, equality of Fₐ(x) and Fₐ(y) implies equality of Fₐ₊₁(x) and Fₐ₊₁(y), if and only if d is 2 or 3. No input length is supplied. A starting tick allowed to depend on a finite dictionary would pose a different question. Inputs with the same population vector may have different orders, so prediction can lose word information.

## Classification

Give each letter i an arbitrary fixed planar step vᵢ. Write Xₙ for the sum of the steps in Wₙ. The sites at tick n are 0, Xₙ and Xₙ+Xₙ₊₁. Let a, b, c be the lengths of the first step, the second step and their sum. We use the Euclidean norm by identifying pairs with complex numbers. The three-site price is Pₙ = (a+b+c)/2. Two-site prices are distances. A placement qualifies when

1. a single finite upper bound on Pₙ works for every n, and
2. at some one tick, Pₙ exceeds all three two-site prices.

The second condition says that removing any site reduces the price at that tick. Equivalently, the sites form a nondegenerate triangle at least once. Essential here means essential to the geometric price. Each site carries the very same bit.

**PadovanPrices.classification.** Prediction and existence of a qualifying placement hold together exactly when d = 3. In particular, the geometry is quantified over all letter assignments. No choice of growth root, contraction rate, placement scale or observation tolerance appears in this test. For d = 2 there are bounded line placements, including ones with a positive total price tending to zero. The demand for a noncollinear observation is substantive.

## Price law

**PadovanPrices.price_law.** Suppose d = 3 and r > 1 satisfies r³ = r+1. At every tick in every qualifying placement,

    Hₙ = 4 Pₙ (Pₙ−a)(Pₙ−b)(Pₙ−c) > 0,
    √(Hₙ/Hₙ₊₁) = r.

For the four labelled points 0, v₀, v₁, v₂ take the six pairwise distances. Define

    Dᵢⱼ = (‖vᵢ‖² + ‖vⱼ‖² − ‖vᵢ−vⱼ‖²)/2,
    Mᵢⱼ = D₀ᵢ D₁ⱼ − D₀ⱼ D₁ᵢ,
    kᵢⱼ = Mᵢⱼ / M₀₁.

Then M₀₁ is strictly positive and (k₀₁, k₁₂, k₂₀) = (1, 1/r, r). Reversing the indices negates a weight. These formulas require exact distances. Since the oriented determinants in the ratio change sign together under reflection, no absolute orientation is identified.

## Reconstruction

**PadovanPrices.reconstruction.** For a word u, form B(u) by adding kᵢⱼ once for each pair of positions in u with letter i strictly before letter j. Assume prediction and any qualifying placement. For every ε > 0 there is N such that, simultaneously for every n ≥ N and every legal w, putting x = Sⁿ(w) and y = Sⁿ⁺¹(w) gives

    |B(xy) − |y|| < ε     and     |B(yx) − |y|| < ε.

In particular rounding to the nearest integer eventually works uniformly. This is an absolute error estimate even for arbitrarily long inputs. It uses the ordered word and the prices. The six prices alone cannot specify an unknown word. The sums use real arithmetic and do not give a noise margin for errors in the distances.

## Order law

**PadovanPrices.order_law.** Work at $d=3$ with any qualifying placement. Let $w$ be a **nonempty** legal input. At tick $n$, write $x=S^n(w)$ and $y=S^{n+1}(w)$. The exact difference $D_n(w)=B(xy)-B(yx)$ satisfies

$$
D_n(w)>0, \qquad
\frac{D_n(w)}{D_{n+1}(w)}
=\sqrt{\frac{H_n}{H_{n+1}}}=\rho.
$$

The first equality is the order law. The second follows from the price law with the root $\rho>1$ of $X^3-X-1$. The order-law statement itself contains no root parameter. The word statistic depends on the input, while the triangle statistic uses only full tiles and their prices. Both denominators are positive by the same results at the next tick. The empty input gives two zero readings, so the strict order law excludes it.

## Uniform rounding

**PadovanPrices.uniform_rounding.** Assume prediction and any qualifying assignment. For every legal input, including the empty word, every $n\ge 0$, and either concatenation $z$ of $x,y$,

$$
\big|B(z)-|y|\big|\le 5280(9/10)^n.
$$

Consequently $\lfloor B(z)+1/2\rfloor=|y|$ for every $n\ge 88$. Tick zero uses the original input and its first image. The number 88 is a sufficient bound, independent of input length and assignment. The bound measures convergence to the target integer, while the exact difference between orders decays by $1/\rho$ per tick. These are different quantities.

## Why the uniform statement matters

For researchers in combinatorics on words, standard balance bounds compare factors of equal length. Here even the input lengths of the two factors can differ. One must show that a collision of two output lengths forces a second collision at the next tick for the entire language. In the higher-degree obstruction the joint range grows faster than any constant times the input cap, although each individual range grows at most linearly. That growth distinguishes the quantifiers over ticks and caps.

For researchers in symbolic dynamics, the reconstruction goes beyond determining the eigenvalue of the substitution matrix. The same three normalized weights, computed from the geometry, control both concatenation orders with an error going to zero uniformly over all factors. Heron's formula and polarization are classical. They convert the given geometric data into a quantity to which the substitution argument applies.

## Relation to arithmetic tensor geometry

In [OpenAI, Arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L175-L191), one shared binary index at planar locations costs half the perimeter of their convex hull. The segment convention gives its length. For three points, even with coincidences, this is exactly the function `bill` in Challenge. The two- and three-site costs above specialize this formula. The companion [Simultaneous adelic comparison and arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L1751-L1770) gives two useful rules. A label determined by taps already at a point can be added there for free. A copy of a given tap is free anywhere in the convex hull of its sites.

The first rule motivates Prediction. The proof uses the finite interface in [ConeSupply.lean](ConeSupply.lean) and its concrete entropy model to turn functional determination on finite caps into a zero increment across extensions. The paper's [supply definition](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L2756-L2759) is motivation for this formulation. No premise about a price system is required of the reader in the six statements. In the second rule, the label stays fixed while a new location is added. A straight segment with the third site in its interior is permitted and costs nothing extra.

Consequently, bounded price and zero extra predictive information alone leave the golden example. The positive price differences, additive placement of tiles and ordered sum are the additional observation model studied here. Arithmetic tensor geometry supplies the price function. It does not impose the observation model, and the compared results do not formalize the adelic comparison or approximation theorems.

## Proof guide

1. The private lemma `bridge` in [Solution.lean](Solution.lean) applies `tap_supply_iff` to the uniform entropy model. For a pair of words take their maximum length as cap. Conversely, global functional determination restricts to each cap. [SupplyBoundary.lean](SupplyBoundary.lean) proves the golden estimate by the contracting conjugate. In the cubic, a sufficiently late length determines the letter counts via successive rounded predictions and the invertible length recurrence, as used in [WordSupply.lean](WordSupply.lean).
2. For d ≥ 4, [WindowCount.lean](WindowCount.lean) uses sliding windows to deduce bounded variation of a letter weight at equal input lengths from a linear upper bound on the number of pairs along unbounded caps. Bounded variation forces a common slope. [HigherSpace.lean](HigherSpace.lean) rules this out on the tiles. The lagged length difference would annihilate two expanding roots of different moduli. [TwoReadings.lean](TwoReadings.lean) transfers the obstruction to later observations by cutting across substituted blocks with bounded end corrections. The first projection must therefore fail to be injective on the set of pairs. [TemporalRank.lean](TemporalRank.lean) and WordSupply implement this step.
3. [WireStability.lean](WireStability.lean) proves that Hₙ is the square of gₙ = det(Xₙ,Xₙ₊₁). For d = 2 the determinant of X₀ and Xₙ is the nth Fibonacci number times g₀. Bounded prices force g₀ = 0, after which every triple is collinear. For the cubic witness, [ExactRecorder.lean](ExactRecorder.lean) assigns (1,0), (−r,1), (1,−r). The initial determinant is one. The factor bounds in [ClockSelection.lean](ClockSelection.lean) give a uniform upper bound on the bills.
4. In the cubic, gₙ₊₃ = gₙ − gₙ₊₂. [ClockSelection.lean](ClockSelection.lean) bounds the residual gₙ₊₁ − gₙ/r by iterating a backward contraction on bounded sequences. That residual vanishes, so one nonzero value makes all values nonzero. Polarization gives Mᵢⱼ = det(v₀,v₁) det(vᵢ,vⱼ). The recurrence now gives the three ratios. WireStability identifies the ordered sum with the normalized signed area. ClockSelection obtains uniform estimates from the factor bounds and [OrderRecord.lean](OrderRecord.lean), controlling both orders for any legal word. The auxiliary estimates are sufficient for convergence and carry no sharp-rate claim.
5. For a cubic input the cross term of its two initial displacements is a positive definite quadratic form on the residual coordinates. [OrderRecord.lean](OrderRecord.lean) proves by descent that a nonempty word cannot give two zero coordinates. Its `swapped` identity gives $D_n=2\rho^{-n}E(w)$, where $E(w)$ is the initial cross term. Substituting the recovered weights via `asSigned` in [Solution.lean](Solution.lean) and using the price law proves the ratio.
6. ClockSelection's `error_bound` controls both orders by $5280(9/10)^n$. The proof bounds the prefix residuals and the prefix area correction, then differences of prefixes and the cross term, uniformly on factors. Solution transports these estimates through the letter coding. Exact rational comparison at $n=88$ gives $5280(9/10)^{88}<1/2$. Monotonicity and the floor inequalities finish the uniform rounding proof.

## Prior work and source reuse

- [G. Banero, On additive complexity of infinite words](https://arxiv.org/abs/1209.4691) studies bounded numbers of sums at fixed factor length and the relation to slope. Here one tests whether a second observed length is a function of the first even for different input lengths.
- [M. Rao, M. Rigo and P. Salimov, Avoiding 2-binomial squares and cubes](https://arxiv.org/abs/1310.4743) uses scattered subword counts of length up to two. Our statistic is a linear combination of these length-two counts. The two concatenations have identical populations. Their weighted pair counts nevertheless separate them strictly for nonempty inputs. The concatenations themselves need not be legal factors.

- [B. Adamczewski, Balances for fixed points of primitive substitutions](https://doi.org/10.1016/S0304-3975(03)00092-6) relates balance to the spectrum. Our comparison uses image lengths at two observation times. It does not assume a general balance theorem.
- [M. Baake and U. Grimm, Diffraction of a model set with complex windows](https://arxiv.org/abs/1904.08285) studies the same plastic substitution and its complex internal space in the context of diffraction.
- [M. Barge, S. Štimac and R. F. Williams, Pure discrete spectrum in substitution tiling spaces](https://doi.org/10.3934/dcds.2013.33.579) (2013), Corollary 3.3, gives a sufficient condition for pure discrete spectrum. Under its Pisot and irreducibility hypotheses, it suffices for the balanced pair algorithm on $ab$ and $ba$ to terminate with coincidence for some distinct letters $a,b$.
- [A. Best and Y. Peres, The Pisot substitution conjecture via edit exponents](https://hexagonmath.org/2612.00557v1) (December 2026 preprint), [Theorem 2](https://hexagonmath.org/pdf/2612.00557v1#page=3), bounds the number of tiles that fail to coincide when two substituted blocks are exchanged. For our Padovan seed $w=0$, we have $S(0)=1$, so $xy=S^n(01)$ and $yx=S^n(10)$. These are exactly the words in their comparison for $a=0,b=1$. Here we measure the difference of weighted pair sums. For every nonempty legal input, its successive ratio is fixed by the geometric prices, even when both sums round to the same length.
- The included PdtMorphic, PdtFamilyBoundaries and InverseTickCount modules reuse Alexander's earlier [family classification](https://palomar-registry.org/entry?id=PALOMAR-2026-09-01-000012) and [root count](https://palomar-registry.org/entry?id=PALOMAR-2026-11-28-000094). The higher-degree proof uses the expanding root construction. Those results concern root distribution. They supply no ordered reconstruction in the statements cited here.
- Alexander's [chiral histories](https://github.com/stalex444/chiral-padovan-histories) and [record stability](https://github.com/stalex444/padovan-record-stability) concern prefix separation and disturbance thresholds. The present problem concerns prediction and ordered sums for all factors. The proofs build on earlier project modules for Padovan words, area, length prediction and supply. All needed sources are included. No claim of priority or independent peer review is made.

## Checking the project

Stephanie Alexander directed the research question. OpenAI Codex (GPT-6) developed the proof and example from earlier project work, ported the Lean modules, wrote the documentation and ran the checks. The repository uses the [MIT license](LICENSE). The metadata describes source relationships and automation. There has been no independent human review. Novelty is unknown.

Use the checked-in toolchain and manifest. Verify the snapshot before rebuilding. On Linux with bubblewrap and working user namespaces, run

    sha256sum -c SHA256SUMS
    lake exe cache get
    lake build
    python3 examples/orders.py | diff -u examples/orders.txt -
    lake comparator --paranoid

On macOS use `shasum -a 256 -c SHA256SUMS` and see [local verification](verification/README.md) for the comparator limitation. Only the six intentional Challenge placeholders use `sorry`. The allowed axioms are propext, Classical.choice and Quot.sound.

The manual [Palomar mechanical preflight](.github/workflows/palomar-preflight.yml) checks a selected public GitHub revision. It has no access to the registry's submission state. See the [submission form](https://submit.palomar-registry.org/) for the separate submission step.
