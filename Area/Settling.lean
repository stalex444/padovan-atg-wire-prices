module
public import Area

@[expose] public section
/- The evolving word changes its shape. Subtract an additive reference
   and the difference contracts under exactly the same substitution. -/
namespace PDT.PadovanArea
open PDT.Padovan Letter
open PDT.Recovery (Plastic)

noncomputable def Q (r : ℝ) := r^2-1
noncomputable def tally (u v t : ℝ) (w : Word) :=
  u * w.count a + v * w.count b + t * w.count c
noncomputable def reference (r : ℝ) := tally (Q r) (Q r ^ 2) (Q r ^ 3)
noncomputable def gap (r : ℝ) (w : Word) := signed r w - reference r w

theorem arithmetic {r : ℝ} (h : Plastic r) :
    0 < Q r ∧ Q r < 1 ∧ r * Q r = 1 ∧ Q r * (1 + Q r - Q r^3) = 1 := by
  obtain ⟨_,_,lo,hi⟩ := PDT.Recovery.box h
  unfold Q
  refine ⟨by linarith,by linarith,?_,?_⟩
  · linear_combination h.2
  · linear_combination (-r^5+3*r^3-r^2-2*r+2)*h.2

theorem additive {r : ℝ} (h : Plastic r) (w : Word) :
    reference r (S w) = Q r * reference r w + w.count c := by
  obtain ⟨e,f,g⟩ := counts w
  unfold reference tally
  rw [e,f,g]
  push_cast
  linear_combination (w.count c : ℝ) * (arithmetic h).2.2.2

theorem gap_step {r : ℝ} (h : Plastic r) (w : Word) :
    gap r (S w) = Q r * gap r w := by
  unfold gap
  rw [renewal h,additive h]
  unfold Q
  ring

theorem gap_law {r : ℝ} (h : Plastic r) (w : Word) (n : ℕ) :
    gap r (S^[n] w) = (Q r)^n * gap r w := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',gap_step h,ih,pow_succ',mul_assoc]

theorem unique_tally {r : ℝ} (h : Plastic r) (u v t : ℝ) :
    (∀ w : Word, signed r (S w) - tally u v t (S w) =
      Q r * (signed r w - tally u v t w)) ↔
      u = Q r ∧ v = Q r^2 ∧ t = Q r^3 := by
  constructor
  · intro hf
    have x := hf [a]
    have y := hf [b]
    have z := hf [c]
    norm_num [signed,area,first,tally,s,List.count_cons,beq_iff_eq] at x y z
    have e : v = Q r * u := by linarith
    have f : t = Q r * v := by linarith
    have dc := (arithmetic h).2.2.2
    have sol : u * (1 + Q r - (Q r)^3) = 1 := by
      rw [f,e] at z
      linarith only [z]
    have hn : 1 + Q r - (Q r)^3 ≠ 0 := by
      intro hh
      rw [hh,mul_zero] at dc
      exact zero_ne_one dc
    have hu := mul_right_cancel₀ hn (sol.trans dc.symm)
    exact ⟨hu,by rw [e,hu];ring,by rw [f,e,hu];ring⟩
  · rintro ⟨rfl,rfl,rfl⟩ w
    exact gap_step h w

theorem count_size (w : Word) : w.count a + w.count b + w.count c = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp <;> omega

theorem linear_reference {r : ℝ} (h : Plastic r) (w : Word) :
    reference r (S w) - (Q r)^2 * (S w).length =
      -((Q r)^2-(Q r)^3)*residual r w := by
  rw [← count_size (S w)]
  obtain ⟨e,f,g⟩ := counts w
  unfold reference tally residual
  rw [e,f,g]
  push_cast
  linear_combination (-(w.count c : ℝ) * Q r * (1-Q r)) * (arithmetic h).2.2.1

theorem seed_exact {r : ℝ} (h : Plastic r) (n : ℕ) :
    signed r (S^[n+1] [a]) - (Q r)^2 * (S^[n+1] [a]).length =
      -(Q r)^(n+2) - ((Q r)^2-(Q r)^3) * traceWord r [a] n := by
  have gd := gap_law h [a] (n+1)
  have g0 : gap r [a] = -Q r := by simp [gap,signed,area,first,reference,tally]
  rw [g0,Function.iterate_succ_apply'] at gd
  unfold gap at gd
  rw [Function.iterate_succ_apply',pow_succ _ (n+1)]
  unfold traceWord
  linarith only [gd,linear_reference h (S^[n] [a])]

theorem seed_residual_limit {r : ℝ} (h : Plastic r) :
    Filter.Tendsto (traceWord r [a]) Filter.atTop (nhds 0) := by
  have hh := (square_limit h).sqrt
  simp only [Real.sqrt_zero,Real.sqrt_sq_eq_abs] at hh
  have hl : Filter.Tendsto (fun n => -|traceWord r [a] n|) Filter.atTop (nhds 0) := by
    simpa using hh.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hh
    (fun _ => neg_abs_le _) (fun _ => le_abs_self _)

theorem absolute_settling {r : ℝ} (h : Plastic r) :
    Filter.Tendsto (fun n : ℕ => signed r (S^[n+1] [a]) - (Q r)^2 * (S^[n+1] [a]).length)
      Filter.atTop (nhds 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (arithmetic h).1.le (arithmetic h).2.1
  simp_rw [seed_exact h, pow_add]
  simpa using ((ht.mul_const ((Q r)^2)).neg.sub
    ((seed_residual_limit h).const_mul ((Q r)^2-(Q r)^3)))

end PDT.PadovanArea
