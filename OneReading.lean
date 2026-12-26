module
public import ClockSelection

@[expose] public section

namespace PDT.Space
noncomputable section
open Filter Topology ClockSelection Padovan Padovan.Letter PadovanArea
open OrderRecord (State state back vx vy)
open Recovery (Plastic)
variable {r : ℝ}

theorem population (w : Word) :
    w.length = w.count a + w.count b + w.count c := by
  induction w with
  | nil => simp
  | cons i w ih => cases i <;> simp <;> omega

theorem next_length (w : Word) : (S w).length = w.length + w.count c := by
  rw [population (S w),(counts w).1,(counts w).2.1,(counts w).2.2,population w]
  omega

theorem discrepancy (hr : Plastic r) (w : Word) :
    ((S w).length : ℝ) - r*w.length =
      (1-r)*vx r w - Q r*vy r w := by
  rw [next_length,population,OrderRecord.vx_eq]
  unfold vy PadovanArea.residual Q
  push_cast
  linear_combination -(w.count c : ℝ)*hr.2

def predict (r : ℝ) (y : ℤ) : ℤ := ⌊r*y + 1/2⌋
def unpackLen (i j k : ℤ) : State := (2*i-k,k-j,j-i)
def fromOne (r : ℝ) (n : ℕ) (y : ℤ) : State :=
  back^[n+1] (unpackLen y (predict r y) (predict r (predict r y)))

theorem unpack_correct (w : Word) :
    unpackLen w.length (S w).length (S (S w)).length = state w := by
  rw [next_length (S w),next_length w,(counts w).2.2,population]
  unfold unpackLen state
  push_cast
  ext <;> simp
  omega

theorem prediction_error (hr : Plastic r) {k : ℕ} {w : Word} (hw : w <:+: W k) (n : ℕ) :
    |((S^[n+1] w).length : ℝ) - r*(S^[n] w).length| ≤ 80*(0.9:ℝ)^n := by
  have f := (factor_bounds hr hw).2
  have a : |vx r (S^[n] w)| ≤ 40*(0.9:ℝ)^n := by
    have t := f (n+1)
    rw [Function.iterate_succ_apply',pow_succ] at t
    change |vy r (S (S^[n] w))| ≤ _
    linarith only [t,show 0 < (0.9:ℝ)^n by positivity]
  have b : |1-r| ≤ 1 := by
    rw [abs_le];constructor <;> linarith [hr.1,(Recovery.box hr).2.1]
  have c : |Q r| ≤ 1 := by
    rw [abs_of_pos (arithmetic hr).1];exact (arithmetic hr).2.1.le
  rw [Function.iterate_succ_apply',discrepancy hr]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  have p := mul_le_of_le_one_left (abs_nonneg (vx r (S^[n] w))) b
  have q := mul_le_of_le_one_left (abs_nonneg (vy r (S^[n] w))) c
  linarith only [p,q,a,f n]

theorem eventual_prediction (hr : Plastic r) :
    ∃ N, ∀ n ≥ N, ∀ k : ℕ, ∀ w : Word, w <:+: W k →
      predict r (S^[n] w).length = ((S^[n+1] w).length : ℤ) := by
  have f : Tendsto (fun n : ℕ => 80*(0.9:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 0.9)
      (by norm_num)).const_mul 80
  obtain ⟨N,hN⟩ := eventually_atTop.mp (f.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  refine ⟨N,fun n hn k w hw => ?_⟩
  have e := abs_lt.mp (lt_of_le_of_lt (prediction_error hr hw n) (hN n hn))
  unfold predict
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith only [e]

theorem one_length (hr : Plastic r) :
    ∃ N, ∀ n ≥ N, ∀ k : ℕ, ∀ w : Word, w <:+: W k →
      fromOne r n (S^[n+1] w).length = state w := by
  obtain ⟨N,h⟩ := eventual_prediction hr
  refine ⟨N,fun n hn k w hw => ?_⟩
  unfold fromOne
  rw [h (n+1) (by omega) k w hw,h (n+1+1) (by omega) k w hw]
  have x : S^[n+1+1] w = S (S^[n+1] w) := Function.iterate_succ_apply' _ _ _
  have y : S^[n+1+1+1] w = S (S^[n+1+1] w) := Function.iterate_succ_apply' _ _ _
  rw [y,x,unpack_correct,OrderRecord.ticks]
  exact (OrderRecord.inverse (n+1)).1 _

/-- One rounded observation suffices in either order. -/
theorem one_reading (hr : Plastic r) :
    ∃ N, ∀ n ≥ N, ∀ k : ℕ, ∀ w : Word, w <:+: W k →
      OrderRecord.read r (w++S w) n = ((S^[n+1] w).length : ℤ) ∧
      OrderRecord.read r (S w++w) n = ((S^[n+1] w).length : ℤ) ∧
      fromOne r n (OrderRecord.read r (w++S w) n) = state w ∧
      fromOne r n (OrderRecord.read r (S w++w) n) = state w := by
  obtain ⟨N,h⟩ := all_rounded hr
  obtain ⟨K,g⟩ := one_length hr
  refine ⟨max N K,fun n hn k w hw => ?_⟩
  obtain ⟨x,y⟩ := h n (by omega) k w hw
  rw [x,y]
  exact ⟨rfl,rfl,g n (by omega) k w hw,g n (by omega) k w hw⟩

theorem size_bound (w : Word) (n : ℕ) :
    (S^[n] w).length ≤ 2^n*w.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (length_S_le _).trans (Nat.mul_le_mul_left 2 ih)

end

end PDT.Space
