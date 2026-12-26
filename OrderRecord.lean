module
public import Area.Settling

@[expose] public section

/- Signed double area, in the earlier calibration. The two inputs are
   juxtaposed first and evolve for the same number of substitutions. -/
namespace PDT.OrderRecord
open PDT.Padovan Letter PDT.PadovanArea
open PDT.Recovery (Plastic K box)
open Filter Topology
noncomputable section
variable {r : ℝ}

def label (w : Word) := w.count a + w.count c
def vx (r : ℝ) (w : Word) := PadovanArea.residual r (S w)
def vy (r : ℝ) (w : Word) := PadovanArea.residual r w
def cross (r : ℝ) (u v : Word) := vx r u * vy r v - vy r u * vx r v
def energy (r : ℝ) (w : Word) := cross r w (S w)

theorem vx_eq (r : ℝ) (w : Word) :
    vx r w = w.count a + (w.count c : ℝ) - r*w.count b := by
  simp [vx,PadovanArea.residual,(counts w).2.1,(counts w).2.2]

theorem next (h : Plastic r) (w : Word) :
    vx r (S w) = -Q r * vy r w - r * vx r w := count_step h w

theorem evolve (h : Plastic r) (w : Word) :
    energy r (S w) = Q r * energy r w := by
  unfold energy cross
  rw [next h (S w)]
  change vx r (S w)*vx r (S w) - vx r w*(-Q r * vx r w - r*vx r (S w)) =
    Q r * (vx r w * vx r w - vy r w * vx r (S w))
  rw [next h w]
  ring

theorem decay_energy (h : Plastic r) (w : Word) (n : ℕ) :
    energy r (S^[n] w) = Q r ^ n * energy r w := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',evolve h,ih,pow_succ',mul_assoc]

theorem bound (h : Plastic r) (w : Word) : (vy r w)^2 ≤ 4 * energy r w := by
  have he : 4 * energy r w =
      (2*vx r w + r*vy r w)^2 + (3*r^2-4)*(vy r w)^2 := by
    unfold energy cross
    rw [next h]
    change 4 * (vx r w * vx r w - vy r w * (-Q r * vy r w - r * vx r w)) = _
    unfold Q
    ring
  have z : 0 ≤ 3*r^2-5 := by linarith [(box h).2.2.1]
  nlinarith only [he,sq_nonneg (2*vx r w+r*vy r w),mul_nonneg z (sq_nonneg (vy r w))]

theorem residual_limit (h : Plastic r) (w : Word) :
    Tendsto (fun n : ℕ => vy r (S^[n] w)) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (arithmetic h).1.le (arithmetic h).2.1
  have hi : Tendsto (fun n : ℕ => 4*energy r (S^[n] w)) atTop (𝓝 0) := by
    simp_rw [decay_energy h]
    simpa using ((ht.mul_const (energy r w)).const_mul 4)
  have hs : Tendsto (fun n : ℕ => (vy r (S^[n] w))^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
      (fun _ => sq_nonneg _) (fun _ => bound h _)
  have hu := hs.sqrt
  simp only [Real.sqrt_zero, Real.sqrt_sq_eq_abs] at hu
  have hl : Tendsto (fun n : ℕ => -|vy r (S^[n] w)|) atTop (𝓝 0) := by simpa using hu.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun _ => neg_abs_le _) (fun _ => le_abs_self _)

theorem round_identity (h : Plastic r) (w : Word) :
    reference r w - (label w : ℝ) = (1-Q r)*(vy r w-vx r w) := by
  have f : Q r ^ 2 = r - Q r := by unfold Q; linear_combination r*h.2
  have g : Q r ^ 3 = 1-Q r ^ 2 := by
    rw [pow_succ, f]
    linear_combination (arithmetic h).2.2.1 - f
  rw [vx_eq]
  unfold reference tally label vy PadovanArea.residual
  push_cast
  rw [g,f]
  linear_combination ((w.count b : ℝ) - w.count c)*(arithmetic h).2.2.1

theorem integer_limit (h : Plastic r) (w : Word) :
    Tendsto (fun n : ℕ => signed r (S^[n] w) - (label (S^[n] w) : ℝ)) atTop (𝓝 0) := by
  have eq (n : ℕ) : signed r (S^[n] w) - (label (S^[n] w) : ℝ) =
      Q r ^ n * gap r w + (1-Q r)*(vy r (S^[n] w)-vy r (S^[n] (S w))) := by
    rw [← gap_law h,← Function.iterate_succ_apply, Function.iterate_succ_apply']
    have g := round_identity h (S^[n] w)
    change signed r _ - _ = gap r _ + (1 - Q r)*(vy r (S^[n] w)-vx r (S^[n] w))
    unfold gap
    linarith only [g]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (arithmetic h).1.le (arithmetic h).2.1
  simp_rw [eq]
  simpa using (ht.mul_const (gap r w)).add
    (((residual_limit h w).sub (residual_limit h (S w))).const_mul (1-Q r))

def read (r : ℝ) (w : Word) (n : ℕ) : ℤ := ⌊signed r (S^[n] w) + 1/2⌋

theorem rounds (h : Plastic r) (w : Word) :
    ∀ᶠ n : ℕ in atTop, read r w n = (label (S^[n] w) : ℤ) := by
  filter_upwards [(Metric.tendsto_nhds.mp (integer_limit h w)) (1/2) (by norm_num)] with n hn
  rw [Real.dist_eq,sub_zero,abs_lt] at hn
  unfold read
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

theorem append (_h : Plastic r) (u v : Word) :
    signed r (u++v) = signed r u + signed r v + cross r u v := by
  induction u with
  | nil => simp [signed,area,cross,vx_eq,vy,PadovanArea.residual]
  | cons x u ih =>
    unfold signed at ih ⊢
    rw [List.cons_append,area,area,ih]
    unfold cross
    simp only [vx_eq]
    cases x <;> simp [first,vy,PadovanArea.residual] <;> ring

theorem swapped (h : Plastic r) (u v : Word) (n : ℕ) :
    signed r (S^[n] (u++v)) - signed r (S^[n] (v++u)) =
      2 * Q r ^ n * cross r u v := by
  have he : reference r (u++v) = reference r (v++u) := by
    simp only [reference,tally,List.count_append,add_comm]
  have hu := gap_law h (u++v) n
  have hv := gap_law h (v++u) n
  have same (w z : Word) (k : ℕ) :
      reference r (S^[k] (w++z)) = reference r (S^[k] (z++w)) := by
    have hc : ∀ i, (S^[k] (w++z)).count i = (S^[k] (z++w)).count i := by
      induction k with
      | zero => intro i; simp [add_comm]
      | succ k ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
        intro i
        cases i <;> simp only [(counts _).1,(counts _).2.1,(counts _).2.2, ih]
    simp only [reference,tally,hc]
  unfold gap at hu hv
  rw [he,append h,same u v n] at hu
  rw [append h] at hv
  have opp : cross r v u = -cross r u v := by unfold cross;ring
  rw [opp] at hv
  linarith only [hu,hv]

theorem descent (h : Plastic r) (i j k : ℕ)
    (f : (i:ℝ) + k = r*j) (g : (j:ℝ) = r*k) : i+j+k = 0 := by
  induction k using Nat.strong_induction_on generalizing i j with
  | h k ih =>
    by_cases hz : k = 0
    · subst k
      simp at g
      subst j
      simpa using f
    have kp : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hj : (k:ℝ) < j := by nlinarith only [g,mul_lt_mul_of_pos_right h.1 kp]
    have e : r * i = (k:ℝ) := by
      linear_combination r*f + r^2*g + (k:ℝ)*h.2
    have hi : (i:ℝ) < k := by
      by_contra! hh
      nlinarith only [e,hh, mul_lt_mul_of_pos_right h.1 (kp.trans_le hh)]
    have i0 : i < k := by exact_mod_cast hi
    have j0 : i ≤ j := by exact_mod_cast (hi.trans hj).le
    have z := ih i i0 (j-i) k (by rw [Nat.cast_sub j0]; linarith) e.symm
    omega

theorem positive (h : Plastic r) (w : Word) (hne : w ≠ []) : 0 < energy r w := by
  have nz : vy r w ≠ 0 ∨ vx r w ≠ 0 := by
    by_contra! hz
    have g := hz.1
    have f := hz.2
    rw [vx_eq] at f
    unfold vy PadovanArea.residual at g
    have eq := descent h _ _ _ (sub_eq_zero.mp f) (sub_eq_zero.mp g)
    exact hne (List.length_eq_zero_iff.mp ((count_size w).symm.trans eq))
  have e := PDT.Recovery.positive h (next h w) nz
  unfold K at e
  unfold energy cross
  change 0 < vx r w * vx r w - vy r w * vx r (S w)
  simpa only [pow_two] using e

theorem strict_order (h : Plastic r) (w : Word) (hne : w ≠ []) (n : ℕ) :
    signed r (S^[n] (S w ++ w)) < signed r (S^[n] (w ++ S w)) := by
  rw [← sub_pos,swapped h]
  exact mul_pos (mul_pos (by norm_num) (pow_pos (arithmetic h).1 _)) (positive h w hne)

abbrev State := ℤ × ℤ × ℤ
def state (w : Word) : State := (w.count a, w.count b, w.count c)
def tick (x : State) : State := (x.2.2, x.1+x.2.2, x.2.1)
def back (x : State) : State := (x.2.1-x.1, x.2.2, x.1)
def unpack (z : State) : State := (z.2.2-z.2.1, z.2.2-z.1, z.1+z.2.1-z.2.2)
def three (r : ℝ) (w : Word) (n : ℕ) : State := (read r w n,read r w (n+1),read r w (n+2))
def recover (n : ℕ) (z : State) : State := back^[n] (unpack z)

theorem undo (x : State) : back (tick x) = x ∧ tick (back x) = x := by
  simp [back,tick]

theorem step (w : Word) : state (S w) = tick (state w) := by
  simp [state,tick,(counts w).1,(counts w).2.1,(counts w).2.2]

theorem joined (u v : Word) : state (u++v) = state u + state v := by
  simp [state, Prod.mk_add_mk]

theorem ticks (n : ℕ) (w : Word) : state (S^[n] w) = tick^[n] (state w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',step,ih,Function.iterate_succ_apply']

theorem inverse (n : ℕ) : Function.LeftInverse (back^[n]) (tick^[n]) ∧
    Function.LeftInverse (tick^[n]) (back^[n]) :=
  ⟨Function.LeftInverse.iterate (fun x => (undo x).1) n,
   Function.LeftInverse.iterate (fun x => (undo x).2) n⟩

theorem three_labels (w : Word) :
    unpack (label w,label (S w),label (S (S w))) = state w := by
  simp only [label,unpack,state,(counts _).1,(counts _).2.1,(counts _).2.2]
  push_cast
  ext <;> simp <;> omega

theorem reads_state (h : Plastic r) (w : Word) :
    ∀ᶠ n : ℕ in atTop, unpack (three r w n) = tick^[n] (state w) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (rounds h w)
  filter_upwards [eventually_ge_atTop k] with n hn
  unfold three
  rw [hk n hn,hk (n+1) (by omega),hk (n+2) (by omega),← ticks]
  simp only [Function.iterate_succ_apply']
  exact three_labels _

theorem unpack_injective : Function.Injective unpack := by
  rintro ⟨x,y,z⟩ ⟨i,j,k⟩ e
  simp [unpack] at e ⊢
  omega

theorem pair_record (h : Plastic r) (u v : Word) :
    ∀ᶠ n : ℕ in atTop, three r (u++v) n = three r (v++u) n ∧
    recover n (three r (u++v) n) = state u + state v := by
  filter_upwards [reads_state h (u++v),reads_state h (v++u)] with n e f
  rw [joined] at e f
  constructor
  · apply unpack_injective
    rw [e,f,add_comm (state u)]
  · unfold recover
    rw [e]
    exact (inverse n).1 _

theorem sum_tick (x : State) : x + tick x = tick^[3] x := by
  simp [tick,Function.iterate_succ_apply']
  all_goals ext <;> simp

theorem settled_pair (h : Plastic r) (w : Word) :
    ∀ᶠ n : ℕ in atTop, three r (w++S w) n = three r (S w++w) n ∧
    recover (n+3) (three r (w++S w) n) = state w := by
  filter_upwards [pair_record h w (S w)] with n e
  refine ⟨e.1,?_⟩
  have f := e.2
  rw [step,sum_tick] at f
  unfold recover at f ⊢
  rw [Nat.add_comm,Function.iterate_add_apply,f]
  exact (inverse 3).1 _

/-- Staggered arrivals in a different device. The swap contrast becomes
    a copy of the original input difference after just four more ticks. -/
theorem staggered (x y : State) :
    tick^[4] ((tick x + y) - (tick y + x)) = x-y := by
  ext <;> simp [Function.iterate_succ_apply',tick] <;> omega

theorem serial_pair (x : State) :
    tick^[8] ((tick (tick x) + x) - (tick x + tick x)) = x := by
  ext <;> simp [Function.iterate_succ_apply',tick] <;> omega

def offset (r : ℝ) (w : Word) := (1-Q r)*(vy r w-vx r w)

theorem amount (h : Plastic r) (w : Word) :
    energy r w = (vx r w)^2 + r*vx r w*vy r w + Q r*(vy r w)^2 := by
  unfold energy cross
  rw [next h]
  change vx r w * vx r w - vy r w * (-Q r * vy r w - r * vx r w) = _
  ring

theorem add_gap (h : Plastic r) (u v : Word) :
    gap r (u++v) = gap r u + gap r v + cross r u v := by
  have a : reference r (u++v) = reference r u + reference r v := by
    simp only [reference,tally,List.count_append,Nat.cast_add];ring
  unfold gap
  rw [append h,a]
  ring

theorem by_state (r : ℝ) (u v : Word) (eq : state u = state v) :
    label u = label v ∧ offset r u = offset r v := by
  simp only [state,Prod.mk.injEq,Nat.cast_inj] at eq
  simp [label,offset,vx_eq,vy,PadovanArea.residual,eq.1,eq.2.1,eq.2.2]

theorem shift_label (w : Word) : label (S (S w)) = w.length := by
  simp only [label,(counts _).1,(counts _).2.1,(counts _).2.2,← count_size w]
  omega

theorem errors (h : Plastic r) (w : Word) (n : ℕ) :
    let z := (S^[n+1] w).length
    let e := offset r (S^[n+3] w)
    let d := (1+Q r)*gap r w
    signed r (S^[n] (w++S w)) - z = Q r ^ n * (d+energy r w) + e ∧
    signed r (S^[n] (S w++w)) - z = Q r ^ n * (d-energy r w) + e := by
  dsimp only
  have aux (z : Word) (hz : state z = tick^[3] (state w)) :
      signed r (S^[n] z) - (S^[n+1] w).length =
      Q r ^ n * gap r z + offset r (S^[n+3] w) := by
    have eq : state (S^[n] z) = state (S^[n+3] w) := by
      rw [ticks,ticks,hz,Function.iterate_add_apply]
    obtain ⟨a,b⟩ := by_state r _ _ eq
    have eq' : label (S^[n+3] w) = (S^[n+1] w).length := by
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' S (n+1),shift_label]
    rw [← eq',← a,← b,← gap_law h]
    have rr : reference r (S^[n] z) - (label (S^[n] z) : ℝ) = offset r (S^[n] z) :=
      round_identity h _
    unfold gap
    linarith only [rr]
  have e1 := aux (w++S w) (by rw [joined,step,sum_tick])
  have e2 := aux (S w++w) (by rw [joined,add_comm,step,sum_tick])
  have opp : cross r (S w) w = -energy r w := by unfold energy cross;ring
  rw [e1,e2,add_gap h,add_gap h,gap_step h,opp]
  unfold energy
  constructor <;> ring

theorem any_delay_fails_on_unrestricted_words (h : Plastic r) (n : ℕ) :
    ∃ w : Word, read r (w++S w) n ≠ read r (S w++w) n := by
  have hp : 0 < 2*Q r ^ n := mul_pos (by norm_num) (pow_pos (arithmetic h).1 _)
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(2*Q r ^ n))
  have kk : (1:ℝ) ≤ k := by
    have h0 : (0:ℝ) < k := lt_trans (by positivity) hk
    exact_mod_cast (show 1 ≤ k by exact_mod_cast h0)
  rw [div_lt_iff₀ hp] at hk
  let w := List.replicate k a
  have j : energy r w = (k:ℝ)^2 := by
    simp [amount h,vx_eq,vy,PadovanArea.residual,w,List.count_replicate]
  have g := swapped h w (S w) n
  change _ = 2 * Q r ^ n * energy r w at g
  rw [j] at g
  refine ⟨w,?_⟩
  intro he
  unfold read at he
  have l := Int.floor_le (signed r (S^[n] (S w ++ w))+1/2)
  have b := Int.lt_floor_add_one (signed r (S^[n] (w ++ S w))+1/2)
  rw [he] at b
  have hh : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith
  linarith only [g,hk,l,b,mul_le_mul_of_nonneg_left hh hp.le]

end
end PDT.OrderRecord
