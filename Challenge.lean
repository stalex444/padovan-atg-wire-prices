module
public import Mathlib

/-!
# Predicting substitution lengths and reconstructing them from planar wire prices

We consider the entire family of d-letter substitutions sending i to i+1
and d−1 to 01. The cost of one shared bit at three sites in arithmetic tensor
geometry is half the perimeter of the triangle. We ask when the prices of a
bounded placement that needs all three sites can recover integer lengths.
The placement rule and the requirement on the three sites are explicit hypotheses.

This project compares exactly these six statements. The first classifies
one-step prediction across all factors. The second adds existence of a
bounded placement with three essential sites at a common tick. The third
extracts the growth rate and normalized weights in the cubic. The fourth
gives uniform recovery for both orders of concatenation. The fifth ties
the exact order gap to the price ratio. The sixth gives a uniform
rounding guarantee from tick 88 onwards, with an explicit error bound.
-/

@[expose] public section
noncomputable section
namespace PDT.ClockSelection

/-- Coordinates of the Euclidean plane. The length below is the complex modulus. -/
abbrev Plane := ℝ × ℝ

/-- Full tiles W_k. The first d are singleton letters, then W_(k+d) is W_k followed by W_(k+1). -/
def family (d : ℕ) (hd : 2 ≤ d) (k : ℕ) : List ℕ :=
  if k < d then [k] else family d hd (k-d) ++ family d hd (k-d+1)
termination_by k
decreasing_by all_goals omega

/-- Replace each letter i by tile W_(n+i), preserving order. On legal words this is n substitutions. -/
def nextWord (d : ℕ) (hd : 2 ≤ d) (n : ℕ) (w : List ℕ) :=
  w.flatMap fun i => family d hd (n+i)

end PDT.ClockSelection

namespace PDT.Space
open ClockSelection

/-- A finite word, with letters encoded by natural numbers. -/
abbrev Tape := List ℕ

/-- A contiguous factor of any full tile, including the empty word. -/
def Legal (d : ℕ) (hd : 2 ≤ d) (w : Tape) : Prop :=
  ∃ n, w <:+: family d hd n

/-- The integer displayed at tick n is the length after n+1 substitutions. -/
def target (d : ℕ) (hd : 2 ≤ d) (n : ℕ) (w : Tape) :=
  (nextWord d hd (n+1) w).length

/-- One fixed vector per letter. Values beyond the d-letter alphabet never enter a legal input. -/
abbrev Steps := ℕ → Plane

/-- The sum of the step vectors of the letters in the word. -/
def finish (v : Steps) (w : Tape) := (w.map v).sum

/-- Complex coordinate of a planar vector. -/
def pt (x : Plane) : ℂ := ⟨x.1,x.2⟩

/-- The price of a shared bit at the ends of the given displacement, in Euclidean length units. -/
def wire (x : Plane) := ‖pt x‖

/-- The planar price of one bit shared at the origin, x and x+y. Collinear sites are allowed. -/
def bill (x y : Plane) := (wire x + wire y + wire (x+y))/2

/-- Removing any single site strictly reduces the three-site price. -/
def Essential (x y : Plane) :=
  wire x < bill x y ∧ wire y < bill x y ∧ wire (x+y) < bill x y

/-- The displacement obtained from the full tile W_n. -/
def site (d : ℕ) (hd : 2 ≤ d) (v : Steps) (n : ℕ) := finish v (family d hd n)

/-- One finite upper bound works for every pair of successive full tiles. -/
def BoundedBill (d : ℕ) (hd : 2 ≤ d) (v : Steps) :=
  ∃ K : ℝ, ∀ n, bill (site d hd v n) (site d hd v (n+1)) ≤ K

/-- At some tick all three sites incur positive extra cost given the other two. -/
def UsefulOnce (d : ℕ) (hd : 2 ≤ d) (v : Steps) :=
  ∃ n, Essential (site d hd v n) (site d hd v (n+1))

/-- Polarization of the three squared distances between 0, x and y. -/
def gramQuote (x y : Plane) := (wire x ^ 2 + wire y ^ 2 - wire (x-y) ^ 2)/2

/-- The two by two minor of the matrix of polarized prices, rows a and b, columns x and y. -/
def minorQuote (a b x y : Plane) :=
  gramQuote a x * gramQuote b y - gramQuote a y * gramQuote b x

/-- The minor for columns i and j divided by the reference minor for 0 and 1. The cubic conclusion ensures a nonzero denominator. -/
def tariff (v : Steps) (i j : ℕ) :=
  minorQuote (v 0) (v 1) (v i) (v j) / minorQuote (v 0) (v 1) (v 0) (v 1)

/-- The sum of the normalized minors over all ordered pairs of positions with the first strictly earlier. -/
def wireRecord (v : Steps) : Tape → ℝ
  | [] => 0
  | i::w => (w.map (tariff v i)).sum + wireRecord v w

/-- The record on both concatenations of consecutive substituted words approaches the next length, uniformly over all legal words. -/
def ReadsLengths (d : ℕ) (hd : 2 ≤ d) (v : Steps) :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ w : Tape, Legal d hd w →
    let x := nextWord d hd n w
    let y := nextWord d hd (n+1) w
    |wireRecord v (x++y) - (target d hd n w : ℝ)| < ε ∧
    |wireRecord v (y++x) - (target d hd n w : ℝ)| < ε

/-- Four times the total price times all three single-site increments. This is four times the squared triangle area. -/
def statistic (x y : Plane) :=
  4 * bill x y * (bill x y - wire x) * (bill x y - wire y) * (bill x y - wire (x+y))

/-- The price statistic on the two full tiles at ticks n and n+1. -/
def sample (d : ℕ) (hd : 2 ≤ d) (v : Steps) (n : ℕ) :=
  statistic (site d hd v n) (site d hd v (n+1))

end PDT.Space
end

noncomputable section
namespace PadovanPrices
open PDT.Space

/-- For a single tick independent of the inputs, equality of the two displayed
lengths forces equality one tick later, for every pair of legal words. -/
def Predicts (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ a : ℕ, ∀ x y : Tape, Legal d hd x → Legal d hd y →
    target d hd a x = target d hd a y → target d hd (a+1) x = target d hd (a+1) y

variable {d : ℕ}

/-- One-step prediction over the entire language is possible exactly for two or three letters. -/
theorem prediction_degrees (hd : 2 ≤ d) :
    Predicts d hd ↔ d = 2 ∨ d = 3 := by
  sorry

/-- Among the predictive systems, the cubic alone admits bounded prices with all three sites essential at one tick. -/
theorem classification (hd : 2 ≤ d) :
    Predicts d hd ∧ (∃ v, BoundedBill d hd v ∧ UsefulOnce d hd v) ↔ d = 3 := by
  sorry

/-- Every such cubic placement has a positive reference minor. The six pair prices
give the cyclic weights, and every two consecutive price statistics give the growth root. -/
theorem price_law (r : ℝ) (hr : 1 < r) (eq : r^3 = r+1) (v : Steps)
    (b : BoundedBill 3 (by decide) v) (u : UsefulOnce 3 (by decide) v) :
    0 < minorQuote (v 0) (v 1) (v 0) (v 1) ∧
    tariff v 0 1 = 1 ∧ tariff v 1 2 = 1/r ∧ tariff v 2 0 = r ∧
    ∀ n : ℕ, 0 < sample 3 (by decide) v n ∧
      Real.sqrt (sample 3 (by decide) v n / sample 3 (by decide) v (n+1)) = r := by
  sorry

/-- Every bounded assignment with three essential sites at some tick reconstructs
the next length uniformly in both concatenation orders whenever prediction holds. -/
theorem reconstruction (hd : 2 ≤ d) (h : Predicts d hd) (v : Steps)
    (b : BoundedBill d hd v) (u : UsefulOnce d hd v) : ReadsLengths d hd v := by
  sorry


open PDT.ClockSelection

/-- The first substituted word followed by the next one, or the opposite order
if the Boolean is true. Each letter keeps the same vector in both records. -/
def paired (d : ℕ) (hd : 2 ≤ d) (v : Steps) (w : Tape) (n : ℕ) (rev : Bool) : ℝ :=
  let x := nextWord d hd n w
  let y := nextWord d hd (n+1) w
  wireRecord v (if rev then y ++ x else x ++ y)

/-- The first real reading minus the second, before any rounding. -/
def orderGap (v : Steps) (w : Tape) (n : ℕ) : ℝ :=
  paired 3 (by decide) v w n false - paired 3 (by decide) v w n true

/-- For any nonempty legal cubic word, the exact order gap is always positive.
Its ratio at successive ticks is the same as the square root of the ratio
of the geometric statistics. No growth root is an input to this identity. -/
theorem order_law (v : Steps) (b : BoundedBill 3 (by decide) v)
    (u : UsefulOnce 3 (by decide) v) (w : Tape) (hw : Legal 3 (by decide) w)
    (hne : w ≠ []) (n : ℕ) :
    0 < orderGap v w n ∧
      orderGap v w n / orderGap v w (n+1) =
      Real.sqrt (sample 3 (by decide) v n / sample 3 (by decide) v (n+1)) := by
  sorry

/-- An explicit error bound for every tick, every legal word, and either order.
Rounding by floor after adding one half gives the later length from tick 88 on.
The cutoff is sufficient. No optimality assertion is made. -/
theorem uniform_rounding (hd : 2 ≤ d) (h : Predicts d hd) (v : Steps)
    (b : BoundedBill d hd v) (u : UsefulOnce d hd v) (w : Tape) (hw : Legal d hd w)
    (n : ℕ) (rev : Bool) :
    |paired d hd v w n rev - (target d hd n w : ℝ)| ≤ 5280 * (9/10 : ℝ)^n ∧
    (88 ≤ n → ⌊paired d hd v w n rev + 1/2⌋ = (target d hd n w : ℤ)) := by
  sorry


end PadovanPrices
end
