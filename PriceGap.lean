module
public import LocalSpread
public import OuterRate

@[expose] public section

namespace PDT.Space
noncomputable section
open ClockSelection Filter
variable {d : ℕ} {r : ℝ}

theorem filter_norm (z : ℂ) (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (u : ℕ → ℝ) (k : ℕ) (K : ℝ), 0 ≤ K →
      (∀ i < d, |u (k+i)| ≤ K) → 0 < d → ‖mode z u d k‖ ≤ B*K := by
  have f (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℕ → ℝ) (k : ℕ) (K : ℝ), 0 ≤ K →
      (∀ i < n, |u (k+i)| ≤ K) → ‖horner z u k n‖ ≤ C*K := by
    induction n with
    | zero => exact ⟨0,le_rfl,fun _ _ _ _ _ => by simp [horner]⟩
    | succ n ih =>
      obtain ⟨C,a,b⟩ := ih
      refine ⟨‖z‖*C+1,by positivity,fun u k K t h => ?_⟩
      rw [horner]
      apply (norm_add_le _ _).trans
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,add_mul,mul_assoc,one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (b u k K t (fun i hi => h i (by omega))) (norm_nonneg _)) (h n (Nat.lt_succ_self _))
  obtain ⟨C,a,b⟩ := f d
  refine ⟨C+1,by positivity,fun u k K t h hd => ?_⟩
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs,add_mul,one_mul]
  exact add_le_add (b u k K t h) (by simpa using h 0 hd)

theorem window_mode (hd : 2 ≤ d) {z : ℂ} (hz : z^d=z+1) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (D K : ℝ), 0 ≤ K →
      (∀ i < d, |sizeAt d hd (k+i+p)-D*sizeAt d hd (k+i)| ≤ K) →
      ‖z‖^k*‖z^p-(D:ℂ)‖ ≤ C*K := by
  obtain ⟨B,b,h⟩ := filter_norm z d
  have m := norm_pos_iff.mpr (initial hd (sizes hd) hz)
  refine ⟨B/‖mode z (sizeAt d hd) d 0‖,by positivity,fun k D K t u => ?_⟩
  have e := h (fun i => sizeAt d hd (i+p)-D*sizeAt d hd i) k K t u (by omega)
  rw [lag_mode (sizes hd) p D hz,norm_mul,norm_pow,norm_mul,← mul_assoc] at e
  rw [div_mul_eq_mul_div,le_div_iff₀ m]
  exact e

theorem two_modes (hd : 2 ≤ d) (_hr : 1 < r) (he : r^d=r+1)
    {z : ℂ} (hz : z^d=z+1) (_hi : 1 < ‖z‖) (lo : ‖z‖ < r) {p : ℕ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (D K : ℝ), 0 ≤ K →
      (∀ i < d, |sizeAt d hd (k+i+p)-D*sizeAt d hd (k+i)| ≤ K) →
      ‖z‖^k ≤ C*K := by
  obtain ⟨B,b,v⟩ := window_mode hd hz p
  obtain ⟨A,a,w⟩ := window_mode hd (z := (r:ℂ)) (by exact_mod_cast he) p
  have h : 0 < r^p - ‖z‖^p := sub_pos.mpr (pow_lt_pow_left₀ lo (norm_nonneg _) hp.ne')
  refine ⟨(A+B)/(r^p-‖z‖^p),by positivity,fun k D K t u => ?_⟩
  have rr : ‖(r:ℂ)‖ = r := Complex.norm_of_nonneg (by linarith)
  have e := w k D K t u
  rw [rr] at e
  have f := v k D K t u
  have q : r^p - ‖z‖^p ≤ ‖(r:ℂ)^p-(D:ℂ)‖ + ‖z^p-(D:ℂ)‖ := by
    have x := norm_sub_norm_le ((r:ℂ)^p) (D:ℂ)
    have y := norm_sub_norm_le (D:ℂ) (z^p)
    rw [norm_pow,rr] at x
    rw [norm_pow,norm_sub_rev] at y
    linarith only [x,y]
  rw [div_mul_eq_mul_div,le_div_iff₀ h,add_mul]
  apply (mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ ‖z‖^k)).trans
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) lo.le k) (norm_nonneg _)).trans e) f

theorem room_index (hr : 1 < r) (d : ℕ) {M : ℕ} (m : 2*r^d ≤ M) :
    ∃ k : ℕ, 2*r^(k+d) ≤ M ∧ (M:ℝ)+1 ≤ (4*r^(d+1))*r^k := by
  have rp : 0 < r := by linarith
  have e : ∃ i : ℕ, (M:ℝ) < 2*r^(i+d) := by
    obtain ⟨i,h⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually
      (eventually_gt_atTop (M:ℝ))).exists
    exact ⟨i,by linarith [pow_le_pow_right₀ hr.le (by omega : i ≤ i+d)]⟩
  have f := Nat.find_spec e
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find e ≠ 0 by
    intro q;rw [q,zero_add] at f;linarith only [f,m])
  rw [h] at f
  have g := Nat.find_min e (by omega : k < Nat.find e)
  refine ⟨k,not_lt.mp g,?_⟩
  rw [mul_assoc,← pow_add,show d+1+k=k.succ+d by omega]
  linarith only [f,one_le_pow₀ (n:=k.succ+d) hr.le]

theorem finite_power_gap (hd : 2 ≤ d) (hr : 1 < r) (he : r^d=r+1)
    {z : ℂ} (hz : z^d=z+1) (hi : 1 < ‖z‖) (lo : ‖z‖ < r) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2*r^d ≤ M → ∀ s : Book, Pairs d hd n M s →
      ∃ k : ℕ, (M:ℝ)+1 ≤ (4*r^(d+1))*r^k ∧ ((M:ℝ)+1)*‖z‖^k ≤ C*s.card := by
  obtain ⟨B,b,u⟩ := two_modes hd hr he hz hi lo (Nat.succ_pos n)
  refine ⟨4*B*((2:ℝ)^(n+1)+1),by positivity,fun M m s h => ?_⟩
  obtain ⟨k,g,f⟩ := room_index hr d m
  obtain ⟨D,K,t,a,l⟩ := finite_slope hd h hr he g
  refine ⟨k,f,?_⟩
  calc
    _ ≤ ((M:ℝ)+1)*(B*K) := mul_le_mul_of_nonneg_left (u k D K t l) (by positivity)
    _ = B*(((M:ℝ)+1)*K) := by ring
    _ ≤ B*(4*s.card*((2:ℝ)^(n+1)+1)) := mul_le_mul_of_nonneg_left a b.le
    _ = _ := by ring
end

end PDT.Space
