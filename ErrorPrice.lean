module
public import TwoReadings

@[expose] public section

namespace PDT.Space
noncomputable section

/-- The scalar premise of the ATG two-error inequality on precisely two sites.
    The external tensor theorem that implies this premise is external to this calculation.
    The label has N values and the full diagonal matrix has N^2 entries. -/
def TwoErrorBound (D : ℝ) (N : ℕ) (e Z : ℝ) : Prop :=
  (1-e)*(share D N-Z) ≤ e * share D (N^2) + share D 3

theorem share_nonneg {D : ℝ} (hD : 0 < D) (N : ℕ) : 0 ≤ share D N :=
  mul_nonneg (Real.log_natCast_nonneg _) (div_pos hD (Real.log_pos (by norm_num))).le

theorem two_error_lower {D e Z : ℝ} {N : ℕ} (hD : 0 < D) (he : e ≤ 1/11)
    (b : TwoErrorBound D N e Z) :
    (4/5)*share D N ≤ Z + (11/10)*share D 3 := by
  have s : share D (N^2) = 2 * share D N := by
    unfold share
    rw [Nat.cast_pow,Real.log_pow]
    push_cast
    ring
  unfold TwoErrorBound at b
  rw [s] at b
  have y := mul_nonneg (sub_nonneg.mpr he) (share_nonneg hD N)
  have c := mul_nonneg (sub_nonneg.mpr he) (share_nonneg hD 3)
  apply le_of_mul_le_mul_left _ (show 0 < 1-e by linarith)
  linarith only [b,y,c]

/-- Any task satisfying the gap still has a strictly positive leading excess
    over the exact one-length benchmark under the scalar ATG premise. -/
theorem robust_gap {α : Type} {T : ℕ → Finset α → Prop} {D : ℝ} (hD : 0 < D)
    (g : Gap T D) : ∃ δ C : ℝ, 0 < δ ∧ ∀ M : ℕ, 5 ≤ M → ∀ s, T M s →
      ∀ e Z : ℝ, e ≤ 1/11 → TwoErrorBound D s.card e Z →
      (1+δ)*share D (M+1) ≤ Z+C := by
  obtain ⟨η,C,c,h⟩ := g
  refine ⟨(4/5)*(1+η)-1,(4/5)*C+(11/10)*share D 3,by linarith,fun M m s f e Z he b => ?_⟩
  linarith only [h M m s f,two_error_lower hD he b]

theorem robust_pair {d : ℕ} (hd : 2 ≤ d) (big : 4 ≤ d) {D : ℝ}
    (hD : 0 < D) (a n : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ ∀ M : ℕ, 5 ≤ M → ∀ s, Later d hd a n M s →
      ∀ e Z : ℝ, e ≤ 1/11 → TwoErrorBound D s.card e Z →
      (1+δ)*share D (M+1) ≤ Z+C :=
  robust_gap hD (later_rates hd big hD a n)

end
end PDT.Space
