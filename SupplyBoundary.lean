module
public import TapEntropy

@[expose] public section

namespace PDT.Space
noncomputable section
open Filter Topology ClockSelection Polynomial

/-- The two-letter target has a uniform contracting discrepancy from the next. -/
theorem golden_shift (k : ℕ) :
    sizeAt 2 (by decide) (k+1) - Real.goldenRatio * sizeAt 2 (by decide) k =
      Real.goldenConj ^ (k+1) := by
  have l := sizes (d:=2) (by decide)
  induction k with
  | zero =>
    rw [l.init (0+1) (by decide),l.init 0 (by decide),pow_one]
    linarith [Real.goldenRatio_add_goldenConj]
  | succ k ih =>
    rw [l.step k,pow_succ,← ih]
    have g := Real.goldenRatio_add_goldenConj
    have e := Real.goldenRatio_mul_goldenConj
    linear_combination -(sizeAt 2 (by decide) (k+1))*g + (sizeAt 2 (by decide) k)*e

theorem golden_error (a : ℕ) (w : Tape) :
    ((target 2 (by decide) (a+1) w : ℂ) -
       (Real.goldenRatio : ℂ) * target 2 (by decide) a w) =
    (Real.goldenConj : ℂ) ^ (a+1+1) * endpoint (Real.goldenConj : ℂ) w := by
  induction w with
  | nil => simp [target,nextWord,endpoint]
  | cons i w ih =>
    have k := golden_shift (a+1+i)
    unfold sizeAt at k
    have p : ((family 2 (by decide) (a+1+i+1)).length : ℂ) -
        (Real.goldenRatio : ℂ) * (family 2 (by decide) (a+1+i)).length =
        (Real.goldenConj : ℂ)^(a+1+i+1) := by exact_mod_cast k
    rw [show a+1+i+1=a+1+1+i by omega,pow_add] at p
    simp only [target,nextWord,List.flatMap_cons,List.length_append,Nat.cast_add,
      endpoint,List.map_cons,List.sum_cons] at ih ⊢
    linear_combination ih + p

theorem golden_supplies :
    ∃ N, ∀ a ≥ N, ∀ M, ∀ A : TapSystem (LegalWords 2 (by decide) M),
      SuppliedTap A (displayAt 2 (by decide) M a) (displayAt 2 (by decide) M (a+1)) := by
  let z := (Real.goldenConj : ℂ)
  have hz : z^2 = z+1 := by unfold z; exact_mod_cast Real.goldenConj_sq
  have hs : ‖z‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_neg Real.goldenConj_neg]
    linarith [Real.neg_one_lt_goldenConj]
  have l := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hs).mul_const (4/(1-‖z‖))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (l.eventually
    (gt_mem_nhds (show (0:ℝ)*(4/(1-‖z‖)) < 1/2 by norm_num)))
  refine ⟨N,fun a h M A => supply_from_control A ?_⟩
  have b (v : LegalWords 2 (by decide) M) :
      |(displayAt 2 (by decide) M (a+1) v : ℝ) -
        Real.goldenRatio * displayAt 2 (by decide) M a v| < 1/2 := by
    obtain ⟨k,t⟩ := v.property.1
    unfold displayAt
    rw [← Real.norm_eq_abs, ← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_natCast,Complex.ofReal_natCast,golden_error,norm_mul,norm_pow]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (complex_factor (d:=2) (by decide) hz hs t)
      (pow_nonneg (norm_nonneg _) _)) (hN (a+1+1) (by omega))
  intro x y e
  have bx := abs_lt.mp (b x)
  have by' := abs_lt.mp (b y)
  rw [e] at bx
  have t₁ : displayAt 2 (by decide) M (a+1) x < displayAt 2 (by decide) M (a+1) y + 1 := by
    exact_mod_cast (show (displayAt 2 (by decide) M (a+1) x : ℝ) <
      displayAt 2 (by decide) M (a+1) y + 1 by linarith)
  have t₂ : displayAt 2 (by decide) M (a+1) y < displayAt 2 (by decide) M (a+1) x + 1 := by
    exact_mod_cast (show (displayAt 2 (by decide) M (a+1) y : ℝ) <
      displayAt 2 (by decide) M (a+1) x + 1 by linarith)
  omega

variable {d : ℕ}
def UniformSupply (hd : 2 ≤ d) (A : ∀ M, TapSystem (LegalWords d hd M)) :=
  ∃ a, ∀ M, SuppliedTap (A M) (displayAt d hd M a) (displayAt d hd M (a+1))

theorem supply_degrees (hd : 2 ≤ d) (A : ∀ M, TapSystem (LegalWords d hd M)) :
    UniformSupply hd A ↔ d = 2 ∨ d = 3 := by
  constructor
  · rintro ⟨a,h⟩
    by_contra e
    obtain ⟨m,k⟩ := higher_not_supplied hd (by omega) a 0
    exact (k m le_rfl (A m)).1 (h m)
  rintro (rfl|rfl)
  · obtain ⟨N,h⟩ := golden_supplies
    exact ⟨N,fun M => h N le_rfl M (A M)⟩
  · obtain ⟨N,h⟩ := cubic_supplies
    exact ⟨N,fun M => h N le_rfl (N+1) M (A M)⟩

theorem supply_pisot (hd : 2 ≤ d) (A : ∀ M, TapSystem (LegalWords d hd M)) :
    UniformSupply hd A ↔
    (∃ z : ℂ, z^d = z+1 ∧ 1 < ‖z‖ ∧ ∀ w : ℂ, w^d = w+1 → w ≠ z → ‖w‖ < 1) :=
  (supply_degrees hd A).trans (InverseTick.forward_pisot_iff hd).symm

def familyMahler (d : ℕ) := ((X ^ d - X - 1 : ℚ[X]).map (algebraMap ℚ ℂ)).mahlerMeasure

theorem supply_capacity (hd : 2 ≤ d) (A : ∀ M, TapSystem (LegalWords d hd M))
    {q : ℝ} (hq : 1 < q) (eq : q^d = q+1) :
    UniformSupply hd A ↔ Real.log q = Real.log (familyMahler d) := by
  have hc : (q : ℂ)^d = (q : ℂ)+1 := by exact_mod_cast eq
  have hn : 1 < ‖(q : ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
    exact hq
  have m : q ≤ familyMahler d := FamilyBoundaries.family_le_mahlerMeasure hd hq eq
  have u := FamilyBoundaries.family_measure_eq_iff_pisot hd hq eq
  rw [supply_pisot]
  constructor
  · rintro ⟨z,_,_,h⟩
    have v : (q : ℂ) = z := by
      by_contra k
      exact (h q hc k).not_ge hn.le
    subst z
    exact congrArg Real.log (u.mpr h).symm
  intro k
  have e : familyMahler d = q := by
    by_contra t
    exact (Real.log_lt_log (by linarith : 0 < q) (lt_of_le_of_ne m (Ne.symm t))).ne k
  exact ⟨q,hc,hn,u.mp e⟩

/-- Entropy per unit of mean duration for a short probability x. -/
def symbolRate (d : ℕ) (x : ℝ) :=
  -(x*Real.log x + (1-x)*Real.log (1-x)) /
    (x*((d-1:ℕ):ℝ) + (1-x)*d)

def rates (d : ℕ) : Set ℝ := symbolRate d '' Set.Icc 0 1

theorem code_penalty {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    -(x * Real.log x) ≤ -(x * Real.log y) + y - x := by
  rcases hx.eq_or_lt with h|h
  · rw [←h];simp [hy.le]
  have m := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hy h)) h.le
  rw [Real.log_div hy.ne' h.ne',mul_sub x (y/x),mul_div_cancel₀ _ h.ne'] at m
  linarith

theorem channel_capacity (hd : 2 ≤ d) {q : ℝ} (hq : 1 < q) (eq : q^d=q+1) :
    IsGreatest (rates d) (Real.log q) := by
  have pos : 0 < q := by linarith
  let u := 1/q^(d-1)
  let v := 1/q^d
  have hu : 0 < u := by unfold u;positivity
  have hv : 0 < v := by unfold v;positivity
  have total : u+v=1 := by
    have e : q^(d-1)*q=q^d := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    unfold u v
    rw [←e]
    field_simp
    linarith
  have hu' : Real.log u = -(((d-1:ℕ):ℝ)*Real.log q) := by
    simp [u, Real.log_pow]
  have hv' : Real.log v = -((d:ℝ)*Real.log q) := by
    simp [v, Real.log_pow]
  have cost (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      0 < x*((d-1:ℕ):ℝ) + (1-x)*d := by
    have a : ((d-1:ℕ):ℝ) = (d:ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [a]
    nlinarith [hx.2,show (2:ℝ) ≤ d by exact_mod_cast hd]
  constructor
  · have p : u ∈ Set.Icc (0:ℝ) 1 := ⟨hu.le,by linarith⟩
    refine ⟨u,p,?_⟩
    unfold symbolRate
    rw [div_eq_iff (cost _ p).ne',show 1-u=v by linarith,hu',hv']
    ring
  rintro _ ⟨x,hx,rfl⟩
  unfold symbolRate
  rw [div_le_iff₀ (cost x hx)]
  have b := code_penalty hx.1 hu
  have c := code_penalty (sub_nonneg.mpr hx.2) hv
  rw [hu'] at b
  rw [hv'] at c
  linarith

/-- No root, scale or area hypothesis in the statement. -/
theorem supply_iff_capacity_match (hd : 2 ≤ d)
    (A : ∀ M, TapSystem (LegalWords d hd M)) :
    UniformSupply hd A ↔ IsGreatest (rates d) (Real.log (familyMahler d)) := by
  obtain ⟨q,⟨hq,e⟩,_⟩ := FamilyBoundaries.family_root_exists_unique hd
  have h := channel_capacity hd hq e
  rw [supply_capacity hd A hq e]
  exact ⟨fun k => k ▸ h,fun k => h.unique k⟩

theorem stable_capacity (hd : 2 ≤ d) :
    (∃ v, Stable d hd v) ∧ IsGreatest (rates d) (Real.log (familyMahler d)) ↔ d = 3 := by
  let A := fun M => entropySystem (LegalWords d hd M)
  rw [← supply_iff_capacity_match hd A]
  exact direct_selection hd A

end
end PDT.Space

