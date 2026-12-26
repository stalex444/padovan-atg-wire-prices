module
public import WireStability

@[expose] public section

noncomputable section
namespace PadovanPrices
open PDT.Space

/-- For a single tick independent of the inputs, equality of the two displayed
lengths forces equality one tick later, for every pair of legal words. -/
def Predicts (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ a : ℕ, ∀ x y : Tape, Legal d hd x → Legal d hd y →
    target d hd a x = target d hd a y → target d hd (a+1) x = target d hd (a+1) y

variable {d : ℕ}

private theorem bridge (hd : 2 ≤ d) :
    Predicts d hd ↔ UniformSupply hd (fun _ => entropySystem _) := by
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a,fun m => supply_from_control _ ?_⟩
    exact fun x y e => h x.val y.val x.property.1 y.property.1 e
  · rintro ⟨a,h⟩
    refine ⟨a,fun x y hx hy e => ?_⟩
    let m := max x.length y.length
    have t := (tap_supply_iff _ _ _).mp (h m)
    exact t ⟨x,hx,le_max_left _ _⟩ ⟨y,hy,le_max_right _ _⟩ e

/-- One-step prediction over the entire language is possible exactly for two or three letters. -/
theorem prediction_degrees (hd : 2 ≤ d) :
    Predicts d hd ↔ d = 2 ∨ d = 3 := by
  rw [bridge hd]
  exact supply_degrees _ _

/-- Among the predictive systems, the cubic alone admits bounded prices with all three sites essential at one tick. -/
theorem classification (hd : 2 ≤ d) :
    Predicts d hd ∧ (∃ v, BoundedBill d hd v ∧ UsefulOnce d hd v) ↔ d = 3 := by
  rw [bridge hd]
  exact price_selects _ _

/-- Every such cubic placement has a positive reference minor. The six pair prices
give the cyclic weights, and every two consecutive price statistics give the growth root. -/
theorem price_law (r : ℝ) (hr : 1 < r) (eq : r^3 = r+1) (v : Steps)
    (b : BoundedBill 3 (by decide) v) (u : UsefulOnce 3 (by decide) v) :
    0 < minorQuote (v 0) (v 1) (v 0) (v 1) ∧
    tariff v 0 1 = 1 ∧ tariff v 1 2 = 1/r ∧ tariff v 2 0 = r ∧
    ∀ n : ℕ, 0 < sample 3 (by decide) v n ∧
      Real.sqrt (sample 3 (by decide) v n / sample 3 (by decide) v (n+1)) = r := by
  obtain ⟨ne,p,q,t⟩ := cubic_prices (r:=r) ⟨hr,eq⟩ b u
  refine ⟨?_,p,q,t,cubic_ratio (r:=r) ⟨hr,eq⟩ b u⟩
  rw [quote_det, ← pow_two]
  exact sq_pos_of_ne_zero ne

/-- Every bounded assignment with three essential sites at some tick reconstructs
the next length uniformly in both concatenation orders whenever prediction holds. -/
theorem reconstruction (hd : 2 ≤ d) (h : Predicts d hd) (v : Steps)
    (b : BoundedBill d hd v) (u : UsefulOnce d hd v) : ReadsLengths d hd v := by
  exact price_recovery hd _ ((bridge hd).mp h) b u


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

open PDT.Padovan (S)
open PDT.PadovanArea (Word signed arithmetic Q)
open PDT.Recovery (Plastic)

private theorem asSigned {r : ℝ} (hr : Plastic r) {v : Steps}
    (b : BoundedBill 3 (by decide) v) (u : UsefulOnce 3 (by decide) v)
    (w : Word) (n : ℕ) (rev : Bool) :
    paired 3 (by decide) v (w.map index) n rev =
      signed r (S^[n] (if rev then S w ++ w else w ++ S w)) := by
  have a (x : Word) : wireRecord v (x.map index) = signed r x := by
    rw [wire_identity hr b u, cubic_area]
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    cases j <;> decide
  cases rev <;>
    simp only [paired, Bool.false_eq_true, ↓reduceIte, same_image, ← List.map_append, a,
      PDT.ClockSelection.joined, ← Function.iterate_succ_apply]

private theorem gap_identity {r : ℝ} (hr : Plastic r) {v : Steps}
    (b : BoundedBill 3 (by decide) v) (u : UsefulOnce 3 (by decide) v)
    (w : Word) (n : ℕ) :
    orderGap v (w.map index) n = 2 * Q r ^ n * PDT.OrderRecord.energy r w := by
  rw [orderGap,asSigned hr b u,asSigned hr b u]
  exact PDT.OrderRecord.swapped hr w (S w) n

private theorem half (n : ℕ) (hn : 88 ≤ n) :
    5280 * (9/10 : ℝ)^n < 1/2 := by
  have p : (9/10 : ℝ)^n ≤ (9/10 : ℝ)^88 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left p (by norm_num)) (by norm_num)

private theorem rounded (x : ℝ) (m : ℕ) (n : ℕ) (hn : 88 ≤ n)
    (h : |x - (m : ℝ)| ≤ 5280 * (9/10 : ℝ)^n) :
    ⌊x + 1/2⌋ = (m : ℤ) := by
  have e := abs_lt.mp (lt_of_le_of_lt h (half n hn))
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- For any nonempty legal cubic word, the exact order gap is always positive.
Its ratio at successive ticks is the same as the square root of the ratio
of the geometric statistics. No growth root is an input to this identity. -/
theorem order_law (v : Steps) (b : BoundedBill 3 (by decide) v)
    (u : UsefulOnce 3 (by decide) v) (w : Tape) (hw : Legal 3 (by decide) w)
    (hne : w ≠ []) (n : ℕ) :
    0 < orderGap v w n ∧
      orderGap v w n / orderGap v w (n+1) =
      Real.sqrt (sample 3 (by decide) v n / sample 3 (by decide) v (n+1)) := by
  obtain ⟨r,hr⟩ := PDT.FamilyBoundaries.family_root_exists (by decide : 2 ≤ 3)
  obtain ⟨k,p⟩ := hw
  rw [same_family,List.infix_map_iff] at p
  obtain ⟨z,_,rfl⟩ := p
  have nz : z ≠ [] := by intro e; exact hne (by rw [e]; rfl)
  have pos (j : ℕ) : 0 < orderGap v (z.map index) j := by
    rw [gap_identity hr b u]
    exact mul_pos (mul_pos (by norm_num) (pow_pos (arithmetic hr).1 j))
      (PDT.OrderRecord.positive hr z nz)
  refine ⟨pos n,?_⟩
  rw [(cubic_ratio hr b u n).2,div_eq_iff (pos (n+1)).ne',gap_identity hr b u,
    gap_identity hr b u,pow_succ]
  linear_combination -(2 * Q r ^ n * PDT.OrderRecord.energy r z) * (arithmetic hr).2.2.1

/-- An explicit error bound for every tick, every legal word, and either order.
Rounding by floor after adding one half gives the later length from tick 88 on.
The cutoff is sufficient. No optimality assertion is made. -/
theorem uniform_rounding (hd : 2 ≤ d) (h : Predicts d hd) (v : Steps)
    (b : BoundedBill d hd v) (u : UsefulOnce d hd v) (w : Tape) (hw : Legal d hd w)
    (n : ℕ) (rev : Bool) :
    |paired d hd v w n rev - (target d hd n w : ℝ)| ≤ 5280 * (9/10 : ℝ)^n ∧
    (88 ≤ n → ⌊paired d hd v w n rev + 1/2⌋ = (target d hd n w : ℤ)) := by
  suffices e : |paired d hd v w n rev - (target d hd n w : ℝ)| ≤ 5280 * (9/10 : ℝ)^n from
    ⟨e,fun hn => rounded _ _ _ hn e⟩
  have c := (classification hd).mp ⟨h,v,b,u⟩
  subst d
  obtain ⟨r,hr⟩ := PDT.FamilyBoundaries.family_root_exists (by decide : 2 ≤ 3)
  obtain ⟨k,p⟩ := hw
  rw [same_family,List.infix_map_iff] at p
  obtain ⟨z,t,rfl⟩ := p
  rw [asSigned hr b u,target,same_image,List.length_map]
  have e := PDT.ClockSelection.error_bound hr t n
  rw [show (9/10 : ℝ) = 0.9 by norm_num]
  cases rev
  · exact e.1
  · exact e.2


end PadovanPrices
end
