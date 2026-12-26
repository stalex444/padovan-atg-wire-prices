module
public import Area.Signals

@[expose] public section
/- Signed area calibrated by the counts of the very same substitution. -/
namespace PDT.PadovanArea
open PDT.Padovan Letter
open PDT.Recovery (Plastic K Mode)

noncomputable def residual (r : ℝ) (w : Word) : ℝ :=
  (w.count b : ℝ) - r * w.count c

noncomputable def traceWord (r : ℝ) (w : Word) (n : ℕ) := residual r (S^[n] w)

theorem count_step {r : ℝ} (h : Plastic r) (w : Word) :
    residual r (S (S w)) = -(r^2-1) * residual r w - r * residual r (S w) := by
  obtain ⟨e,f,g⟩ := counts w
  obtain ⟨_,j,k⟩ := counts (S w)
  unfold residual
  rw [j,k,e,f,g]
  push_cast
  linear_combination -(w.count c : ℝ) * h.2

theorem count_mode {r : ℝ} (h : Plastic r) (w : Word) : Mode r (traceWord r w) := by
  intro n
  simp only [traceWord,Function.iterate_succ_apply']
  exact count_step h _

theorem traced {r : ℝ} (h : Plastic r) (w : Word) (n : ℕ) :
    let x := traceWord r w
    updates r (x n) (x (n+1)) (x (n+2)) (x (n+3)) :=
  ⟨count_mode h w n,count_mode h w (n+1)⟩

theorem seed (r : ℝ) :
    let x := traceWord r [a]
    x 0 = 0 ∧ x 1 = 1 ∧ x 2 = -r ∧ x 3 = 1 := by
  simp [traceWord,residual,Function.iterate_succ_apply',s]

theorem seed_K {r : ℝ} (h : Plastic r) (n : ℕ) :
    let x := traceWord r [a]
    K (x n) (x (n+1)) (x (n+2)) = (r^2-1)^n := by
  let x := traceWord r [a]
  change K (x n) (x (n+1)) (x (n+2)) = _
  induction n with
  | zero =>
    have e : x 0 = 0 ∧ x 1 = 1 ∧ x 2 = -r ∧ x 3 = 1 := seed r
    norm_num [K,e.1,e.2.1]
  | succ n ih =>
    have hp : 0 < (r^2-1)^n := pow_pos (by linarith [h.1, (PDT.Recovery.box h).2.2.1]) _
    have hne : K (x n) (x (n+1)) (x (n+2)) ≠ 0 := by rw [ih]; exact hp.ne'
    have step := ((PDT.Recovery.identify r (r^2-1) _ _ _ (x (n+3)) hne).mpr (traced h [a] n)).1
    rw [ih] at step
    exact step.trans (pow_succ' _ _).symm

theorem generation_area {r : ℝ} (h : Plastic r) (n : ℕ) (w : Word) :
    let x := traceWord r [a]
    observed (x n) (x (n+1)) (x (n+2)) (x (n+3)) w = (r^2-1)^n * signed r w := by
  let x := traceWord r [a]
  have hk : K (x n) (x (n+1)) (x (n+2)) = (r^2-1)^n := seed_K h n
  have hn : x n ≠ 0 ∨ x (n+1) ≠ 0 := by
    by_contra! hz
    have hp : 0 < (r^2-1)^n := pow_pos (by linarith [(PDT.Recovery.box h).2.2.1]) _
    simp [K,hz.1,hz.2] at hk
    linarith
  exact (factorization h (traced h [a] n) hn w).trans (congrArg (· * signed r w) hk)

/-- Fix the letter record and move the calibration four-window by one generation.
    For every allowed record of length ≥ 4, the sign survives all finite shifts. -/
theorem persistence {r : ℝ} (h : Plastic r) (n : ℕ) {k : ℕ} {w : Word}
    (hw : w <:+: S^[k] [a]) (hl : 4 ≤ w.length) :
    let x := traceWord r [a]
    let A := fun m => observed (x m) (x (m+1)) (x (m+2)) (x (m+3)) w
    0 < A n ∧ r * A (n+1) = A n := by
  have ht := sharp_floor h hw hl
  have hp : 0 < (r^2-1)^n := pow_pos (by linarith [(PDT.Recovery.box h).2.2.1]) _
  dsimp only
  rw [generation_area h n w, generation_area h (n+1) w]
  refine ⟨mul_pos hp (lt_of_lt_of_le ht.1 ht.2.1),?_⟩
  rw [pow_succ]
  linear_combination ((r^2-1)^n * signed r w) * h.2

/-- The b-minus-t-c count residual remains bounded on the seed iterates
    for just one constant slope. A quantitative decay bound precedes the converse. -/
theorem decay {r : ℝ} (h : Plastic r) (n : ℕ) :
    (traceWord r [a] n)^2 ≤ 4 * (r^2-1)^n := by
  let x := traceWord r [a]
  have eq : K (x n) (x (n+1)) (x (n+2)) = (r^2-1)^n := seed_K h n
  have H : 4 * (r^2-1)^n = (2*x (n+1)+r*x n)^2 + (3*r^2-4)*(x n)^2 := by
    have step : x (n+2) = -(r^2-1)*x n - r*x (n+1) := count_mode h [a] n
    rw [← eq]
    unfold K
    rw [step]
    ring
  have bnd : 0 ≤ 3*r^2-5 := by linarith [(PDT.Recovery.box h).2.2.1]
  change (x n)^2 ≤ _
  nlinarith [sq_nonneg (2*x (n+1)+r*x n), mul_nonneg bnd (sq_nonneg (x n))]

theorem square_limit {r : ℝ} (h : Plastic r) :
    Filter.Tendsto (fun n => (traceWord r [a] n)^2) Filter.atTop (nhds 0) := by
  have ht : Filter.Tendsto (fun n : ℕ => (4:ℝ) * (r^2-1)^n) Filter.atTop (nhds 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ r^2-1 by linarith [(PDT.Recovery.box h).2.2.1])
      (by linarith [(PDT.Recovery.box h).2.2.2])
    simpa using hp.const_mul 4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => sq_nonneg _) (decay h)

theorem coarse {r : ℝ} (h : Plastic r) (n : ℕ) :
    |traceWord r [a] n| ≤ 2 := by
  have ht : (r^2-1)^n ≤ 1 := pow_le_one₀ (by linarith [(PDT.Recovery.box h).2.2.1])
    (by linarith [(PDT.Recovery.box h).2.2.2])
  apply abs_le.mpr
  constructor <;> nlinarith [decay h n]

theorem count_growth (n : ℕ) : n+1 ≤ (S^[5*n+2] [a]).count c := by
  have step (w : Word) : 2 * w.count c ≤ (S^[5] w).count c := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      (counts _).2.2, (counts _).2.1, (counts _).1]
    omega
  induction n with
  | zero => decide
  | succ n ih =>
    have h5 := step (S^[5*n+2] [a])
    rw [show 5*(n+1)+2 = 5 + (5*n+2) by omega,Function.iterate_add_apply]
    omega

theorem unique_slope {r : ℝ} (h : Plastic r) (t : ℝ) :
    (∃ M : ℝ, ∀ n, |traceWord t [a] n| ≤ M) ↔ t = r := by
  constructor
  · rintro ⟨M,hM⟩
    by_contra ne
    have hp : 0 < |r-t| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ne))
    obtain ⟨n,hn⟩ := exists_nat_gt ((M+2)/|r-t|)
    have hn' := (div_lt_iff₀ hp).mp hn
    let k := 5*n+2
    have hg : (n:ℝ) + 1 ≤ ((S^[k] [a]).count c : ℝ) := by exact_mod_cast count_growth n
    have hdiff : |traceWord t [a] k - traceWord r [a] k| ≤ M+2 := by
      have ht := (abs_add_le (traceWord t [a] k) (-traceWord r [a] k))
      rw [abs_neg] at ht
      rw [sub_eq_add_neg]
      linarith only [ht,hM k,coarse h k]
    have eq : traceWord t [a] k - traceWord r [a] k =
        (r-t) * ((S^[k] [a]).count c : ℝ) := by unfold traceWord residual; ring
    rw [eq,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ ((S^[k] [a]).count c : ℝ) from Nat.cast_nonneg _)] at hdiff
    nlinarith [mul_le_mul_of_nonneg_left hg hp.le]
  · rintro rfl
    exact ⟨2,coarse h⟩

end PDT.PadovanArea
