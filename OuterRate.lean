module
public import ExactRecorder

@[expose] public section
namespace PDT.Space
noncomputable section
open ComplexConjugate InverseTick
variable {d : ℕ}

/-- The initial reduction to two real equations follows the local proof of
    FamilyBoundaries.quartic_conj_norm_gt_one. -/
theorem quartic_power (w : ℂ) (hw : w ^ 4 = w + 1) (him : w.im ≠ 0) :
    (123:ℝ)/100 < ‖w‖^4 := by
  have hw0 : w ≠ 0 := by intro h; apply him; rw [h]; simp
  set σ : ℝ := 2 * w.re with hσ
  set s : ℝ := Complex.normSq w with hs
  have hspos : 0 < s := by rw [hs]; exact Complex.normSq_pos.mpr hw0
  have hsum : w + conj w = (σ : ℂ) := by rw [Complex.add_conj, hσ]
  have hprod : w * conj w = (s : ℂ) := by rw [Complex.mul_conj, hs]
  have hquad : w ^ 2 = (σ : ℂ) * w - (s : ℂ) := by rw [← hsum, ← hprod]; ring
  have hred : w ^ 4 = ((σ:ℂ)^3 - 2*(s:ℂ)*(σ:ℂ)) * w + ((s:ℂ)^2 - (σ:ℂ)^2*(s:ℂ)) := by
    calc w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = ((σ:ℂ) * w - (s:ℂ)) ^ 2 := by rw [hquad]
      _ = (σ:ℂ)^2 * w^2 - 2*(σ:ℂ)*(s:ℂ)*w + (s:ℂ)^2 := by ring
      _ = (σ:ℂ)^2 * ((σ:ℂ) * w - (s:ℂ)) - 2*(σ:ℂ)*(s:ℂ)*w + (s:ℂ)^2 := by rw [hquad]
      _ = ((σ:ℂ)^3 - 2*(s:ℂ)*(σ:ℂ)) * w + ((s:ℂ)^2 - (σ:ℂ)^2*(s:ℂ)) := by ring
  have hAB : ((σ:ℂ)^3 - 2*(s:ℂ)*(σ:ℂ) - 1) * w + ((s:ℂ)^2 - (σ:ℂ)^2*(s:ℂ) - 1) = 0 := by
    linear_combination hw - hred
  have hABc : ((σ:ℂ)^3 - 2*(s:ℂ)*(σ:ℂ) - 1) * conj w
      + ((s:ℂ)^2 - (σ:ℂ)^2*(s:ℂ) - 1) = 0 := by
    have h := congrArg conj hAB
    simpa [map_add, map_mul, map_sub, map_pow, map_one, map_ofNat,
      Complex.conj_ofReal] using h
  have hne : w - conj w ≠ 0 := by
    rw [sub_ne_zero]; intro h; exact him (Complex.conj_eq_iff_im.mp h.symm)
  have hA : (σ:ℂ)^3 - 2*(s:ℂ)*(σ:ℂ) - 1 = 0 := by
    have hfac : ((σ:ℂ)^3 - 2*(s:ℂ)*(σ:ℂ) - 1) * (w - conj w) = 0 := by
      linear_combination hAB - hABc
    rcases mul_eq_zero.mp hfac with h | h
    · exact h
    · exact absurd h hne
  have hB : (s:ℂ)^2 - (σ:ℂ)^2*(s:ℂ) - 1 = 0 := by linear_combination hAB - w * hA
  have hEqA : σ^3 - 2*s*σ - 1 = 0 := by exact_mod_cast hA
  have hEqB : s^2 - σ^2*s - 1 = 0 := by exact_mod_cast hB
  have hσne : σ ≠ 0 := by intro h; rw [h] at hEqA; norm_num at hEqA
  have hσ2 : 0 < σ^2 := by positivity
  have hs2 : 1 < s^2 := by nlinarith [mul_pos hσ2 hspos, hEqB]
  have hs1 : 1 < s := by nlinarith [hs2, hspos]
  have hnorm : ‖w‖ ^ 2 = s := by rw [hs]; exact (Complex.normSq_eq_norm_sq w).symm
  have f : -σ*(s^2+1) = s := by linear_combination s*hEqA + σ*hEqB
  have e : (s^2-1)*(s^2+1)^2 = s^3 := by
    calc
      _ = s*(-σ*(s^2+1))^2 := by linear_combination (s^2+1)^2*hEqB
      _ = s^3 := by rw [f];ring
  rw [show ‖w‖^4 = s^2 by rw [← hnorm];ring]
  by_contra! b
  have u : (s^2+1)^2 < 5 := by
    have z := pow_le_pow_left₀ (by positivity : 0 ≤ s^2+1)
      (show s^2+1 ≤ 223/100 by linarith) 2
    linarith
  have v := mul_lt_mul_of_pos_left u (by linarith : 0 < s^2-1)
  rw [e] at v
  have q : s^2 < s^3 := by nlinarith [mul_pos (sub_pos.mpr hs1) hspos, mul_lt_mul_of_pos_right hs1 (sq_pos_of_pos hspos)]
  linarith

theorem outer_cos {u : ℝ} (hd : 5 ≤ d) (hu : 1 < u)
    (hg : G d u = 2*Real.pi*1) : 0 ≤ cfun d u := by
  have up : 0 < u := by linarith
  have v : u^2 ≤ (u^d)^2 :=
    pow_le_pow_left₀ up.le (by simpa using pow_le_pow_right₀ hu.le (by omega : 1 ≤ d)) _
  have e := cfun_mul (n:=d) up
  have y : phi d u ≤ Real.pi/2 := by
    apply Real.arccos_le_pi_div_two.mpr
    apply div_nonneg _ (by positivity)
    linarith only [v,e]
  have m := Real.arccos_nonneg (cfun d u)
  have k : (5:ℝ) ≤ d := by exact_mod_cast hd
  have a := mul_le_mul_of_nonneg_right k m
  unfold G theta at hg
  apply Real.arccos_le_pi_div_two.mp
  linarith only [hg,a,y]

/-- In every degree from four up there is an outside root whose fourth
    power in modulus is larger than the positive root. -/
theorem outer_separation (hd : 4 ≤ d) {r : ℝ} (hr : 1 < r) (he : r^d = r+1) :
    ∃ z : ℂ, z^d=z+1 ∧ 1 < ‖z‖ ∧ ‖z‖ < r ∧ r < ‖z‖^4 := by
  have small : 2 ≤ d := by omega
  have rr := FamilyBoundaries.family_descent hd hr he
  obtain ⟨s,hs0,hs1,hs⟩ := exists_s small
  obtain ⟨u,hu,hur,hg⟩ := exists_level_outer hr he 1 le_rfl (by omega)
  obtain ⟨hy,him,hn⟩ := level_root small hs0 hs he (by linarith) hur hg
  refine ⟨zr d u,hy,by rwa [hn],by rwa [hn],?_⟩
  by_cases h : d = 4
  · subst d
    exact rr.trans (quartic_power _ hy him.ne')
  have up : 0 < u := by linarith
  have a := outer_cos (by omega : 5 ≤ d) hu (by simpa using hg)
  have b : 2 < (u^d)^2 := by
    rw [cfun_mul up]
    nlinarith [mul_nonneg up.le a]
  have c : 4 < (u^4)^d := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    nlinarith [sq_pos_of_pos (sub_pos.mpr b)]
  rw [hn]
  by_contra! bad
  have p := pow_le_pow_left₀ (by positivity) bad d
  linarith only [p,he,rr,c]
end

end PDT.Space
