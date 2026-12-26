module
public import InverseTickCount
public import OrderRecord

@[expose] public section

/- The length target in the family W_(i+d) = W_i W_(i+1). -/
namespace PDT.ClockSelection
noncomputable section
open Filter Topology ComplexConjugate

structure Lengths (d : ℕ) (L : ℕ → ℝ) : Prop where
  init : ∀ j < d, L j = 1
  step : ∀ n, L (n+d) = L n + L (n+1)

structure Areas (d : ℕ) (A : ℕ → ℝ) (t D : ℝ) : Prop where
  init : ∀ j < d, A j = 0
  step : ∀ n, A (n+d) = A n + A (n+1) + t*D^n

variable {d : ℕ} {A L : ℕ → ℝ} {t D : ℝ}

/-- The signed area of a tile is a first-order filter of the length increments. -/
theorem link (hd : 2 ≤ d) (l : Lengths d L) (a : Areas d A t D) (n : ℕ) :
    A (n+1) - D*A n = t*(L (n+1)-L n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n+1 < d
    · rw [a.init _ h,a.init n (by omega),l.init _ h,l.init n (by omega)]
      ring
    by_cases k : n < d
    · have e : n+1 = 0 + d := by omega
      rw [e,a.step,l.step,a.init _ k,l.init _ k,a.init 0 (by omega),
        a.init (0+1) (by omega),l.init 0 (by omega),l.init (0+1) (by omega)]
      ring
    obtain ⟨m,rfl⟩ : ∃ m, n = m+d := ⟨n-d,by omega⟩
    rw [show m+d+1=m+1+d by omega,a.step,a.step m,l.step,l.step m,pow_succ]
    linear_combination ih m (by omega) + ih (m+1) (by omega)

def diff (t D : ℝ) (L : ℕ → ℝ) (n : ℕ) :=
  (t-1)*L (n+2) + D*L (n+1) - t*L n

theorem filter_error (hd : 2 ≤ d) (l : Lengths d L) (a : Areas d A t D) (n : ℕ) :
    diff t D L n = (A (n+1+d)-L (n+2)) - D*(A (n+d)-L (n+1)) := by
  have f := link hd l a (n+d)
  rw [show n+d+1=n+1+d by omega,l.step,l.step n] at f
  unfold diff
  linear_combination -f

/-- A finite linear combination of d consecutive samples. -/
def horner (z : ℂ) (u : ℕ → ℝ) (n : ℕ) : ℕ → ℂ
  | 0 => 0
  | j+1 => z * horner z u n j + (u (n+j) : ℂ)

def mode (z : ℂ) (u : ℕ → ℝ) (d n : ℕ) := horner z u n d - (u n : ℂ)

theorem horner_shift (z : ℂ) (u : ℕ → ℝ) (n j : ℕ) :
    horner z u (n+1) j + z^j*(u n : ℂ) = z*horner z u n j + (u (n+j) : ℂ) := by
  induction j with
  | zero => simp [horner]
  | succ j ih =>
    rw [horner,horner,pow_succ,show n+1+j=n+(j+1) by omega]
    linear_combination z*ih

theorem grow (l : Lengths d L) {z : ℂ} (hz : z^d=z+1) (n : ℕ) :
    mode z L d n = z^n * mode z L d 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have f := horner_shift z L n d
    rw [hz,l.step,Complex.ofReal_add] at f
    rw [pow_succ',mul_assoc,← ih]
    unfold mode
    linear_combination f

theorem initial (hd : 2 ≤ d) (l : Lengths d L) {z : ℂ} (hz : z^d=z+1) :
    mode z L d 0 ≠ 0 := by
  have h (k : ℕ) (hk : k ≤ d) : (z-1)*horner z L 0 k = z^k-1 := by
    induction k with
    | zero => simp [horner]
    | succ k ih =>
      rw [horner,l.init (0+k) (by omega),Complex.ofReal_one,pow_succ]
      linear_combination z*ih (by omega)
  have h0 := h d le_rfl
  rw [hz] at h0
  unfold mode
  rw [l.init 0 (by omega),Complex.ofReal_one]
  intro e
  rw [sub_eq_zero.mp e] at h0
  have bad : (1:ℂ) = 0 := by linear_combination -h0
  exact one_ne_zero bad

def poly (t D : ℝ) (z : ℂ) := ((t:ℂ)-1)*z^2 + (D:ℂ)*z - (t:ℂ)

theorem poly_mode (l : Lengths d L) {z : ℂ} (hz : z^d=z+1) (n : ℕ) :
    mode z (diff t D L) d n = z^n * (poly t D z * mode z L d 0) := by
  have h (j : ℕ) : horner z (diff t D L) n j =
      ((t:ℂ)-1)*horner z L (n+2) j + (D:ℂ)*horner z L (n+1) j -
        (t:ℂ)*horner z L n j := by
    induction j with
    | zero => simp [horner]
    | succ j ih =>
      simp only [horner,ih,diff, show n+2+j=n+j+2 by omega,show n+1+j=n+j+1 by omega]
      push_cast
      ring
  calc
    _ = ((t:ℂ)-1)*mode z L d (n+2) + (D:ℂ)*mode z L d (n+1) - (t:ℂ)*mode z L d n := by
      unfold mode
      rw [h]; unfold diff; push_cast; ring
    _ = _ := by
      rw [grow l hz (n+2),grow l hz (n+1),grow l hz n,pow_add,pow_succ]
      unfold poly
      ring

theorem mode_bound {u : ℕ → ℝ} {N : ℕ} {K : ℝ}
    (b : ∀ n ≥ N, |u n| ≤ K) (z : ℂ) (d : ℕ) :
    ∃ M, ∀ n ≥ N, ‖mode z u d n‖ ≤ M := by
  have h (j : ℕ) : ∃ M, ∀ n ≥ N, ‖horner z u n j‖ ≤ M := by
    induction j with
    | zero => exact ⟨0,fun _ _ => by simp [horner]⟩
    | succ j ih =>
      obtain ⟨M,hM⟩ := ih
      refine ⟨‖z‖*M + K,fun n hn => ?_⟩
      rw [horner]
      apply (norm_add_le _ _).trans
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_left (hM n hn) (norm_nonneg _))
        (b _ (by omega))
  obtain ⟨M,hM⟩ := h d
  refine ⟨M+K,fun n hn => ?_⟩
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add (hM n hn) (b n hn)

theorem necessary (hd : 2 ≤ d) (l : Lengths d L) (a : Areas d A t D)
    {N : ℕ} {K : ℝ} (b : ∀ n ≥ N, |A (n+d)-L (n+1)| ≤ K)
    {z : ℂ} (hz : z^d=z+1) (big : 1 < ‖z‖) : poly t D z = 0 := by
  have f (n : ℕ) (hn : N ≤ n) : |diff t D L n| ≤ K+|D| * K := by
    rw [filter_error hd l a]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (b (n+1) (by omega))
      (mul_le_mul_of_nonneg_left (b n hn) (abs_nonneg _))
  obtain ⟨M,hM⟩ := mode_bound f z d
  by_contra bad
  have pos := norm_pos_iff.mpr (mul_ne_zero bad (initial hd l hz))
  obtain ⟨n,hn,hg⟩ := ((eventually_ge_atTop N).and
    ((tendsto_pow_atTop_atTop_of_one_lt big).eventually
      (eventually_gt_atTop (M / ‖poly t D z * mode z L d 0‖)))).exists
  have q := hM n hn
  rw [poly_mode l hz,norm_mul,norm_pow] at q
  exact (not_lt_of_ge q) ((div_lt_iff₀ pos).mp hg)

theorem no_three {x y z : ℂ} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : poly t D x = 0) (b : poly t D y = 0) (c : poly t D z = 0) : False := by
  unfold poly at *
  have f : ((t:ℂ)-1)*(x+y)+D = 0 := by
    apply (mul_eq_zero.mp (show (x-y)*(((t:ℂ)-1)*(x+y)+D) = 0 by
      linear_combination a-b)).resolve_left (sub_ne_zero.mpr xy)
  have g : ((t:ℂ)-1)*(x+z)+D = 0 := by
    apply (mul_eq_zero.mp (show (x-z)*(((t:ℂ)-1)*(x+z)+D) = 0 by
      linear_combination a-c)).resolve_left (sub_ne_zero.mpr xz)
  have h : (t:ℂ)-1 = 0 := by
    apply (mul_eq_zero.mp (show (y-z)*((t:ℂ)-1) = 0 by
      linear_combination f-g)).resolve_left (sub_ne_zero.mpr yz)
  have bad : (1:ℂ) = 0 := by linear_combination -a + x*f - (x*y+1)*h
  exact one_ne_zero bad

theorem three_outside (hd : 4 ≤ d) :
    ∃ x y z : ℂ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x^d=x+1 ∧ 1 < ‖x‖ ∧ y^d=y+1 ∧ 1 < ‖y‖ ∧ z^d=z+1 ∧ 1 < ‖z‖ := by
  have h : 2 ≤ d := by omega
  obtain ⟨r,⟨hr1,hr⟩,_⟩ := FamilyBoundaries.family_root_exists_unique h
  obtain ⟨s,hs0,hs1,hs⟩ := InverseTick.exists_s h
  obtain ⟨u,hu1,hur,hg⟩ := InverseTick.exists_level_outer hr1 hr 1 le_rfl (by omega)
  obtain ⟨hy,him,hn⟩ := InverseTick.level_root h hs0 hs hr (by linarith) hur hg
  let y := InverseTick.zr d u
  change y^d = y+1 at hy
  change 0 < y.im at him
  refine ⟨r,y,conj y,?_,?_,?_,?_,?_,hy,?_,?_,?_⟩
  · intro e; rw [← e,Complex.ofReal_im] at him; exact lt_irrefl _ him
  · intro e
    have ee := congrArg Complex.im e
    rw [Complex.ofReal_im,Complex.conj_im] at ee
    linarith
  · intro e
    have ee := congrArg Complex.im e
    rw [Complex.conj_im] at ee
    linarith
  · exact_mod_cast hr
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)];exact hr1
  · exact hn.symm ▸ hu1
  · rw [← map_pow,hy,map_add,map_one]
  · rw [Complex.norm_conj];exact hn.symm ▸ hu1

/-- Failure even on consecutive full tiles. No contraction or normalization
    assumption is needed. Both t and D range over all real numbers. -/
theorem unbounded (hd : 4 ≤ d) (l : Lengths d L) (a : Areas d A t D)
    (N : ℕ) (K : ℝ) : ∃ n ≥ N, K < |A (n+d)-L (n+1)| := by
  by_contra! b
  obtain ⟨x,y,z,hxy,hxz,hyz,e,f,g,h,i,j⟩ := three_outside hd
  have u {z : ℂ} := necessary (by omega : 2 ≤ d) l a b (z := z)
  exact no_three hxy hxz hyz (u e f) (u g h) (u i j)

abbrev Plane := ℝ × ℝ
def det (x y : Plane) := x.1*y.2-x.2*y.1

/-- Full substituted words, their lengths, and their signed areas. -/
structure Tiles (d : ℕ) (L A : ℕ → ℝ) (V : ℕ → Plane) : Prop where
  lengths : Lengths d L
  init : ∀ j < d, A j = 0
  vectors : ∀ n, V (n+d) = V n + V (n+1)
  areas : ∀ n, A (n+d) = A n + A (n+1) + det (V n) (V (n+1))

def Scales (V : ℕ → Plane) (D : ℝ) :=
  ∀ n, det (V (n+1)) (V (n+2)) = D * det (V n) (V (n+1))
def swap (A : ℕ → ℝ) (V : ℕ → Plane) (n : ℕ) :=
  A n + A (n+1) - det (V n) (V (n+1))

variable {V : ℕ → Plane}

theorem scale_pow (s : Scales V D) (n : ℕ) :
    det (V n) (V (n+1)) = det (V 0) (V 1)*D^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [s n,ih,pow_succ];ring

theorem rec_areas (h : Tiles d L A V) (s : Scales V D) :
    Areas d A (det (V 0) (V 1)) D :=
  ⟨h.init,fun n => by rw [h.areas,scale_pow s]⟩

theorem linear_scales {a b c e : ℝ}
    (h : ∀ n, V (n+1) = (a*(V n).1+b*(V n).2,c*(V n).1+e*(V n).2)) :
    Scales V (a*e-b*c) := by
  intro n
  have f (x y : Plane) :
      det (a*x.1+b*x.2,c*x.1+e*x.2) (a*y.1+b*y.2,c*y.1+e*y.2) =
      (a*e-b*c)*det x y := by simp [det];ring
  simpa only [← h n,← h (n+1)] using f (V n) (V (n+1))

theorem higher_failure (hd : 4 ≤ d) (h : Tiles d L A V) (s : Scales V D)
    (N : ℕ) (K : ℝ) : ∃ n ≥ N, K < |A (n+d)-L (n+1)| :=
  unbounded hd h.lengths (rec_areas h s) N K

/-- Even allowing any planar steps, the quadratic has determinant multiplier −1. -/
theorem golden_scales (h : Tiles 2 L A V) : Scales V (-1) := by
  intro n
  rw [h.vectors]
  simp [det]
  ring

theorem golden_failure (h : Tiles 2 L A V) (N : ℕ)
    (u : ∀ n ≥ N, |A (n+2)-L (n+1)| ≤ 1/2)
    (v : ∀ n ≥ N, |swap A V n-L (n+1)| ≤ 1/2) : False := by
  let t := det (V 0) (V 1)
  have a := rec_areas h (golden_scales h)
  obtain ⟨r,⟨hr1,hr⟩,_⟩ := FamilyBoundaries.family_root_exists_unique (by decide : 2 ≤ 2)
  have q := necessary le_rfl h.lengths a u (z := (r:ℂ)) (by exact_mod_cast hr)
    (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]; exact hr1)
  have f : (t-1)*r^2 + (-1)*r - t = 0 := by
    unfold poly at q
    exact_mod_cast q
  rw [hr] at f
  have small : |det (V N) (V (N+1))| ≤ 1/2 := by
    have hu := abs_le.mp (u N le_rfl)
    have hv := abs_le.mp (v N le_rfl)
    rw [h.areas] at hu
    unfold swap at hv
    exact abs_le.mpr (by constructor <;> linarith)
  rw [scale_pow (golden_scales h),abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one] at small
  have tt : t ≤ 1/2 := (abs_le.mp small).2
  nlinarith

open PDT.Padovan Letter PDT.PadovanArea
open PDT.Recovery (Plastic)
open PDT.OrderRecord (vx vy)

def W (n : ℕ) := S^[n] [a]
def vec (r : ℝ) (n : ℕ) : Plane := (vx r (W n),vy r (W n))
def len (n : ℕ) : ℝ := (W n).length
def reading (r : ℝ) (n : ℕ) := signed r (W n)

theorem wnext (n : ℕ) : W (n+1) = S (W n) := Function.iterate_succ_apply' _ _ _

theorem joined (n : ℕ) (u v : Word) : S^[n] (u++v) = S^[n] u ++ S^[n] v := by
  have f (x y : Word) : S (x++y) = S x ++ S y := by
    induction x with
    | nil => simp
    | cons i x ih => simp [ih]
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,f]

theorem wcubic (n : ℕ) : W (n+3) = W n ++ W (n+1) := by
  unfold W
  rw [Function.iterate_add_apply]
  change S^[n] ([a]++[b]) = _
  rw [joined,Function.iterate_succ_apply]
  rfl

variable {r : ℝ}

theorem cubic_tiles (hr : Plastic r) : Tiles 3 len (reading r) (vec r) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro i hi;interval_cases i <;> simp [len,W,Function.iterate_succ_apply',s]
  · intro n;simp [len,wcubic]
  · intro i hi
    interval_cases i <;> simp [reading,W,Function.iterate_succ_apply',s,signed,area,first]
  · intro n
    ext <;> simp [vec,wcubic,OrderRecord.vx_eq,vy,PadovanArea.residual] <;> ring
  · intro n
    unfold reading
    rw [wcubic,OrderRecord.append hr]
    rfl

theorem cubic_scales (hr : Plastic r) : Scales (vec r) (Q r) := by
  intro n
  rw [show n+2 = n+1+1 by rfl]
  unfold vec
  rw [wnext (n+1),wnext n]
  exact OrderRecord.evolve hr (W n)

def Both (d : ℕ) (L A : ℕ → ℝ) (V : ℕ → Plane) (N : ℕ) (K : ℝ) :=
  ∀ n ≥ N, |A (n+d)-L (n+1)| ≤ K ∧ |swap A V n-L (n+1)| ≤ K

theorem cubic_both (hr : Plastic r) (ε : ℝ) (he : 0 < ε) :
    ∃ N, Both 3 len (reading r) (vec r) N ε := by
  have f := OrderRecord.integer_limit hr [a]
  have eq1 (n : ℕ) : OrderRecord.label (W (n+3)) = (W (n+1)).length := by
    rw [show n+3=n+1+1+1 by rfl,wnext (n+1+1),wnext (n+1),OrderRecord.shift_label]
  have g : Tendsto (fun n => reading r (n+3)-len (n+1)) atTop (𝓝 0) := by
    have q := (tendsto_add_atTop_nat 3)
    have a := f.comp q
    change Tendsto (fun n => signed r (W (n+3)) -
      (OrderRecord.label (W (n+3)) : ℝ)) atTop (𝓝 0) at a
    simp_rw [eq1] at a
    exact a
  have g' : Tendsto (fun n => swap (reading r) (vec r) n-len (n+1)) atTop (𝓝 0) := by
    have u := tendsto_pow_atTop_nhds_zero_of_lt_one (arithmetic hr).1.le (arithmetic hr).2.1
    have q := g.sub ((u.const_mul (2*det (vec r 0) (vec r 1))))
    rw [mul_zero,sub_zero] at q
    refine q.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [swap]
    rw [(cubic_tiles hr).areas,scale_pow (cubic_scales hr)]
    ring
  apply eventually_atTop.mp
  filter_upwards [(Metric.tendsto_nhds.mp g) ε he, (Metric.tendsto_nhds.mp g') ε he]
    with n hn hn'
  rw [Real.dist_eq,sub_zero] at hn hn'
  exact ⟨hn.le,hn'.le⟩

/-- Test on the consecutive full tiles. This allows every real factor and
    every scale. The tolerance even permits both half-integer endpoints. -/
def Passes (d : ℕ) : Prop :=
  ∃ (L A : ℕ → ℝ) (V : ℕ → Plane) (D : ℝ) (N : ℕ),
    Tiles d L A V ∧ Scales V D ∧ Both d L A V N (1/2)

theorem selection (hd : 2 ≤ d) : Passes d ↔ d = 3 := by
  constructor
  · rintro ⟨L,A,V,D,N,h,s,b⟩
    by_cases h2 : d = 2
    · subst d; exact (golden_failure h N (fun n hn => (b n hn).1)
        (fun n hn => (b n hn).2)).elim
    by_contra f
    obtain ⟨n,hn,w⟩ := higher_failure (by omega : 4 ≤ d) h s N (1/2)
    exact w.not_ge (b n hn).1
  · rintro rfl
    obtain ⟨r,hr⟩ := FamilyBoundaries.family_root_exists (by decide : 2 ≤ 3)
    obtain ⟨N,b⟩ := cubic_both hr (1/2) (by norm_num)
    exact ⟨_,_,_,_,_,cubic_tiles hr,cubic_scales hr,b⟩

theorem pisot_form (hd : 3 ≤ d) :
    Passes d ↔ (∃ z : ℂ, z^d = z+1 ∧ 1 < ‖z‖ ∧
      ∀ w : ℂ, w^d = w+1 → w ≠ z → ‖w‖ < 1) := by
  rw [selection (by omega),InverseTick.forward_pisot_iff (by omega)]
  omega

/- No rate assumption in the cubic rigidity result. -/
def g (V : ℕ → Plane) (n : ℕ) := det (V n) (V (n+1))
def residue (r : ℝ) (V : ℕ → Plane) (n : ℕ) := g V (n+1) - Q r*g V n

theorem cubic_gap (h : Tiles 3 L A V) (n : ℕ) :
    g V (n+3) = g V n - g V (n+2) := by
  unfold g
  rw [show n+3+1=n+1+3 by omega,h.vectors (n+1),h.vectors n]
  simp [det]; ring

theorem back_rule (hr : Plastic r) (h : Tiles 3 L A V) (n : ℕ) :
    residue r V n = (1-r)*residue r V (n+4) + (1-Q r)*residue r V (n+5) := by
  unfold residue Q
  rw [cubic_gap h (n+3),cubic_gap h (n+2),cubic_gap h (n+1),cubic_gap h n]
  linear_combination ((1-r)*(g V n-g V (n+1))-g V (n+2))*hr.2

theorem shrink (hr : Plastic r) (h : Tiles 3 L A V) {B : ℝ} {N : ℕ}
    (b : ∀ n ≥ N, |residue r V n| ≤ B) (n : ℕ) (hn : N ≤ n) :
    |residue r V n| ≤ 0.58 * B := by
  rw [back_rule hr h]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_neg (show 1-r < 0 by linarith [hr.1]),
    abs_of_pos (show 0 < 1-Q r by linarith [(arithmetic hr).2.1])]
  have hp := (abs_nonneg _).trans (b n hn)
  have t : r-Q r ≤ 0.58 := by
    unfold Q;linarith [(Recovery.box hr).2.1,(Recovery.box hr).2.2.1]
  nlinarith only [mul_le_mul_of_nonneg_right t hp,
    mul_le_mul_of_nonneg_left (b (n+4) (by omega)) (show 0 ≤ -(1-r) by linarith [hr.1]),
    mul_le_mul_of_nonneg_left (b (n+5) (by omega)) (show 0 ≤ 1-Q r by linarith [(arithmetic hr).2.1])]

theorem forced_rate (hr : Plastic r) (h : Tiles 3 L A V) {N : ℕ} {K : ℝ}
    (b : ∀ n ≥ N, |g V n| ≤ K) : Scales V (Q r) := by
  have est (j n : ℕ) (hn : N ≤ n) :
      |residue r V n| ≤ 0.58^j * (K+|Q r| * K) := by
    induction j generalizing n with
    | zero =>
      rw [pow_zero,one_mul]
      apply (abs_sub _ _).trans
      rw [abs_mul]
      exact add_le_add (b (n+1) (by omega))
        (mul_le_mul_of_nonneg_left (b n hn) (abs_nonneg _))
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact shrink hr h ih n hn
  have vanish : ∀ n ≥ N, residue r V n = 0 := by
    intro n hn
    have f : Tendsto (fun j : ℕ => 0.58^j * (K+|Q r| * K)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (0.58:ℝ) by norm_num) (by norm_num)).mul_const (K+|Q r| * K)
    exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds f
      (Eventually.of_forall fun j => est j n hn))
  have back (k n : ℕ) (hn : N ≤ n+k) : residue r V n = 0 := by
    induction k generalizing n with
    | zero => exact vanish n hn
    | succ k ih =>
      rw [back_rule hr h,ih (n+4) (by omega),ih (n+5) (by omega)]
      ring
  intro n
  exact sub_eq_zero.mp (back N n (by omega))

theorem bounded_gap (h : Tiles d L A V) {N : ℕ} {K : ℝ} (b : Both d L A V N K)
    (n : ℕ) (hn : N ≤ n) : |g V n| ≤ K := by
  obtain ⟨f,p⟩ := b n hn
  rw [h.areas,abs_le] at f
  unfold swap at p
  rw [abs_le] at p
  unfold g
  exact abs_le.mpr (by constructor <;> linarith)

theorem forced_unit (hr : Plastic r) (h : Tiles 3 L A V) {N : ℕ} {K : ℝ}
    (b : Both 3 L A V N K) : det (V 0) (V 1) = 1 := by
  have s := forced_rate hr h (bounded_gap h b)
  have q := necessary (by decide : 2 ≤ 3) h.lengths (rec_areas h s)
    (N := N) (K := K) (fun n hn => (b n hn).1) (z := (r:ℂ))
    (by exact_mod_cast hr.2) (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hr.1])]; exact hr.1)
  have f : (det (V 0) (V 1)-1)*r^2 + Q r*r - det (V 0) (V 1) = 0 := by
    unfold poly at q;exact_mod_cast q
  have e : (det (V 0) (V 1)-1) * (r^2-1) = 0 := by
    linear_combination f-(arithmetic hr).2.2.1
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (arithmetic hr).1.ne')

/-- Bounded error for both orders, at any fixed tolerance, fixes all three
    pair determinants. There is no assumed scale law or choice of unit. -/
theorem forced_weights (hr : Plastic r) (h : Tiles 3 L A V) {N : ℕ} {K : ℝ}
    (b : Both 3 L A V N K) :
    det (V 0) (V 1) = 1 ∧ det (V 1) (V 2) = 1/r ∧ det (V 2) (V 0) = r := by
  have s := forced_rate hr h (bounded_gap h b)
  have f := forced_unit hr h b
  have u := s 0
  rw [f,mul_one] at u
  refine ⟨f,u.trans ?_,?_⟩
  · apply (eq_div_iff (show r ≠ 0 by linarith [hr.1])).mpr
    rw [mul_comm];exact (arithmetic hr).2.2.1
  · have v := s 1
    rw [u,h.vectors 0] at v
    have w : det (V 2) (V 0 + V 1) = det (V 2) (V 0)-det (V 1) (V 2) := by
      simp [det];ring
    rw [w,u] at v
    unfold Q at v
    linear_combination v+r*hr.2

/- All contiguous factors. A deliberately coarse uniform bound suffices.
   The sharp whole-unit threshold remains a separate interval proof. -/
open PDT.OrderRecord (cross energy offset)

theorem vy_add (u v : Word) :
    vy r (u++v) = vy r u + vy r v := by
  simp [vy,PadovanArea.residual];ring

theorem vx_add (u v : Word) :
    vx r (u++v) = vx r u + vx r v := by
  simp [OrderRecord.vx_eq];ring

theorem vy_a (hr : Plastic r) (n : ℕ) :
    |vy r (W n)| ≤ 2*(0.9:ℝ)^n := by
  have h : (vy r (W n))^2 ≤ 4*(r^2-1)^n := decay hr n
  have p : (r^2-1)^n ≤ ((0.9:ℝ)^2)^n :=
    pow_le_pow_left₀ (arithmetic hr).1.le (by unfold Q; linarith [(Recovery.box hr).2.2.2]) _
  rw [← pow_mul,Nat.mul_comm,pow_mul] at p
  have k : 0 < (0.9:ℝ)^n := by positivity
  nlinarith [sq_abs (vy r (W n))]

theorem prefix_y (hr : Plastic r) {k : ℕ} {p : Word} (hp : p <+: W k) (n : ℕ) :
    |vy r (S^[n] p)| ≤ 20*(0.9:ℝ)^n := by
  induction k generalizing p n with
  | zero =>
    have h0 : p <+: [a] := hp
    have e : p = [] ∨ p = [a] := by
      rcases h0 with ⟨t,e⟩
      cases p with
      | nil => exact Or.inl rfl
      | cons x p => simp at e; simp [e]
    rcases e with rfl|rfl
    · have f : S^[n] [] = [] := Function.iterate_fixed S_nil n
      rw [f];simp [vy,PadovanArea.residual];positivity
    · exact (vy_a hr n).trans (by gcongr; norm_num)
  | succ k ih =>
    rw [wnext] at hp
    obtain ⟨v,i,hv,rfl⟩ := prefix_cut _ _ hp
    have f := ih ((List.prefix_append _ _).trans hv : v <+: W k) (n+1)
    rw [pow_succ,Function.iterate_succ_apply] at f
    cases i
    · simp only [bit, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      linarith [abs_nonneg (vy r (S^[n] (S v)))]
    · simp only [bit,↓reduceIte,joined,vy_add]
      apply (abs_add_le _ _).trans
      have e : |vy r (S^[n] [a])| ≤ 2*(0.9:ℝ)^n := vy_a hr n
      linarith only [f,e]

theorem prefix_gap (hr : Plastic r) {k : ℕ} {p : Word} (hp : p <+: W k) :
    |gap r p| ≤ 100 := by
  have q0 := (arithmetic hr).1
  have q1 : Q r ≤ 0.756 := (Recovery.box hr).2.2.2.le
  have ga : gap r [a] = -Q r := by simp [gap,signed,area,first,reference,tally]
  induction k generalizing p with
  | zero =>
    have h0 : p <+: [a] := hp
    rcases h0 with ⟨t,e⟩
    cases p with
    | nil => norm_num [gap,signed,area,reference,tally]
    | cons x p => simp at e; simp only [e.1,e.2.1,ga,abs_neg,abs_of_pos q0];linarith
  | succ k ih =>
    rw [wnext] at hp
    obtain ⟨v,i,hv,rfl⟩ := prefix_cut _ _ hp
    have pre : v <+: W k := (List.prefix_append _ _).trans hv
    have m : |gap r (S v)| ≤ 75.6 := by
      rw [gap_step hr,abs_mul,abs_of_pos q0]
      nlinarith only [mul_le_mul_of_nonneg_left (ih pre) q0.le,q1]
    cases i
    · simp only [bit,Bool.false_eq_true,↓reduceIte,List.append_nil];linarith
    · have f := prefix_y hr pre 1
      norm_num at f
      have cr : cross r (S v) [a] = -vy r (S v) := by
        unfold cross; simp [OrderRecord.vx_eq,vy,PadovanArea.residual]
      simp only [bit,↓reduceIte,OrderRecord.add_gap hr,ga,cr]
      rw [abs_le]
      constructor <;> linarith [abs_le.mp m,abs_le.mp f]

theorem pref_coord (hr : Plastic r) {k : ℕ} {p : Word} (hp : p <+: W k) :
    |vx r p| ≤ 20 ∧ |vy r p| ≤ 20 := by
  have h1 : |vy r (S p)| ≤ 20 * (0.9:ℝ)^1 := prefix_y hr hp 1
  exact ⟨h1.trans (by norm_num),by simpa using prefix_y hr hp 0⟩

theorem cross_est {x y u v B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B)
    (hu : |u| ≤ B) (hv : |v| ≤ B) : |x*v-y*u| ≤ 2*B*B := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  have b := (abs_nonneg _).trans hx
  linarith only [mul_le_mul hx hv (abs_nonneg _) b,mul_le_mul hy hu (abs_nonneg _) b]

theorem factor_bounds (hr : Plastic r) {k : ℕ} {w : Word} (hw : w <:+: W k) :
    |gap r w| ≤ 1000 ∧ ∀ n : ℕ, |vy r (S^[n] w)| ≤ 40*(0.9:ℝ)^n := by
  obtain ⟨p,s,e⟩ := hw
  have hpw : p++w <+: W k := ⟨s,by simpa [List.append_assoc] using e⟩
  have hp : p <+: W k := (List.prefix_append _ _).trans hpw
  constructor
  · obtain ⟨x,y⟩ := pref_coord hr hp
    obtain ⟨z,t⟩ := pref_coord hr hpw
    have c : |cross r p (p++w)| ≤ 2*20*20 := cross_est x y z t
    have u : cross r p (p++w) = cross r p w := by
      unfold cross;rw [vx_add,vy_add];ring
    rw [u] at c
    have h1 := prefix_gap hr hpw
    rw [OrderRecord.add_gap hr] at h1
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h1,abs_le.mp c,abs_le.mp (prefix_gap hr hp)]
  · intro n
    have u := prefix_y hr hpw n
    rw [joined,vy_add] at u
    rw [abs_le]
    constructor <;> linarith [abs_le.mp u,abs_le.mp (prefix_y hr hp n)]

theorem uniform_estimates (hr : Plastic r) {k : ℕ} {w : Word} (hw : w <:+: W k) (n : ℕ) :
    |energy r w| ≤ 3200 ∧ |offset r (S^[n+3] w)| ≤ 80*(0.9:ℝ)^n := by
  have f := (factor_bounds hr hw).2
  have x (j : ℕ) : |vy r (S^[j] w)| ≤ 40 := by
    have a : (0.9:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith only [f j,a]
  constructor
  · have b : |vx r (S w)| ≤ 40 := x 2
    have c : |vx r w| ≤ 40 := x 1
    have e : |vy r w| ≤ 40 := x 0
    exact (cross_est c e b c).trans (by norm_num)
  · have p (j : ℕ) (hj : n ≤ j) : |vy r (S^[j] w)| ≤ 40*(0.9:ℝ)^n :=
      (f j).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj) (by norm_num))
    have hx : |vx r (S^[n+3] w)| ≤ 40*(0.9:ℝ)^n := by
      have a := p (n+3+1) (by omega)
      rw [Function.iterate_succ_apply'] at a
      exact a
    have c : |1-Q r| ≤ 1 := by rw [abs_le];constructor <;> linarith [(arithmetic hr).1,(arithmetic hr).2.1]
    unfold offset
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) c).trans
    apply (abs_sub _ _).trans
    linarith only [hx,p (n+3) (by omega)]

theorem error_bound (hr : Plastic r) {k : ℕ} {w : Word} (hw : w <:+: W k) (n : ℕ) :
    |signed r (S^[n] (w++S w)) - (S^[n+1] w).length| ≤ 5280*(0.9:ℝ)^n ∧
    |signed r (S^[n] (S w++w)) - (S^[n+1] w).length| ≤ 5280*(0.9:ℝ)^n := by
  have fg := (factor_bounds hr hw).1
  obtain ⟨fe,fo⟩ := uniform_estimates hr hw n
  have p := arithmetic hr
  have q : |Q r^n| ≤ (0.9:ℝ)^n := by
    rw [abs_of_nonneg (pow_nonneg p.1.le n)]
    exact pow_le_pow_left₀ p.1.le (by unfold Q;linarith [(Recovery.box hr).2.2.2]) _
  have v : |(1+Q r)*gap r w| ≤ 2000 := by
    rw [abs_mul,abs_of_pos (show 0 < 1+Q r by linarith [p.1])]
    have h := mul_le_mul (show 1+Q r ≤ 2 by linarith [p.2.1]) fg (abs_nonneg _) (by norm_num)
    linarith only [h]
  have b (x : ℝ) (hx : |x| ≤ 5200) :
      |Q r^n*x+offset r (S^[n+3] w)| ≤ 5280*(0.9:ℝ)^n := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith only [fo,mul_le_mul q hx (abs_nonneg _) (by positivity)]
  obtain ⟨i,j⟩ := OrderRecord.errors hr w n
  rw [i,j]
  exact ⟨b _ ((abs_add_le _ _).trans (by linarith only [v,fe])),
    b _ ((abs_sub _ _).trans (by linarith only [v,fe]))⟩

/-- One time for every allowed seed at every positive accuracy. -/
theorem all_factors (hr : Plastic r) {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ k : ℕ, ∀ w : Word, w <:+: W k →
      |signed r (S^[n] (w++S w)) - (S^[n+1] w).length| < ε ∧
      |signed r (S^[n] (S w++w)) - (S^[n+1] w).length| < ε := by
  have f : Tendsto (fun n : ℕ => 5280*(0.9:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 0.9)
      (by norm_num)).const_mul 5280
  obtain ⟨N,hN⟩ := eventually_atTop.mp (f.eventually (gt_mem_nhds he))
  refine ⟨N,fun n hn k w hw => ?_⟩
  obtain ⟨i,j⟩ := error_bound hr hw n
  exact ⟨lt_of_le_of_lt i (hN n hn),lt_of_le_of_lt j (hN n hn)⟩

theorem all_rounded (hr : Plastic r) :
    ∃ N, ∀ n ≥ N, ∀ k : ℕ, ∀ w : Word, w <:+: W k →
      OrderRecord.read r (w++S w) n = ((S^[n+1] w).length : ℤ) ∧
      OrderRecord.read r (S w++w) n = ((S^[n+1] w).length : ℤ) := by
  obtain ⟨N,hN⟩ := all_factors hr (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨N,fun n hn k w hw => ?_⟩
  obtain ⟨i,j⟩ := hN n hn k w hw
  rw [abs_lt] at i j
  unfold OrderRecord.read
  rw [Int.floor_eq_iff,Int.floor_eq_iff]
  push_cast
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/- Higher degrees can hide the exchange without recovering the target. -/
theorem inside_pair (hd : 5 ≤ d) : ∃ z : ℂ, z^d=z+1 ∧ 0 < z.im ∧ ‖z‖ < 1 := by
  have h : 2 ≤ d := by omega
  obtain ⟨s,hs0,hs1,hs⟩ := InverseTick.exists_s h
  obtain ⟨u,hu1,hur,hg⟩ := InverseTick.exists_level_inner hs0 hs1 hs ((d-1)/2)
    (by omega) (by omega)
  obtain ⟨r,⟨hr1,hr⟩,_⟩ := FamilyBoundaries.family_root_exists_unique h
  obtain ⟨hy,him,hn⟩ := InverseTick.level_root h hs0 hs hr hu1 (by linarith) hg
  exact ⟨_,hy,him,by rw [hn];exact hur⟩

def family (d : ℕ) (hd : 2 ≤ d) (k : ℕ) : List ℕ :=
  if k < d then [k] else family d hd (k-d) ++ family d hd (k-d+1)
termination_by k
decreasing_by all_goals omega

theorem split_family (hd : 2 ≤ d) (k : ℕ) :
    family d hd (k+d) = family d hd k ++ family d hd (k+1) := by
  rw [family,ite_eq_right (by omega),Nat.add_sub_cancel]

def endpoint (z : ℂ) (w : List ℕ) := (w.map fun i => z^i).sum

theorem end_add (z : ℂ) (v w : List ℕ) :
    endpoint z (v++w) = endpoint z v + endpoint z w := by simp [endpoint]

variable {z : ℂ}

theorem end_tile (hd : 2 ≤ d) (hz : z^d=z+1) (k : ℕ) :
    endpoint z (family d hd k) = z^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < d
    · rw [family,ite_eq_left h];simp [endpoint]
    obtain ⟨m,rfl⟩ : ∃ m, k = m+d := ⟨k-d,by omega⟩
    rw [split_family,end_add,ih m (by omega),ih (m+1) (by omega),pow_add z m d,hz,pow_succ]
    ring

theorem complex_prefix (hd : 2 ≤ d) (hz : z^d=z+1) (hs : ‖z‖ < 1)
    {k : ℕ} {p : List ℕ} (hp : p <+: family d hd k) :
    ‖endpoint z p‖ * (1-‖z‖) ≤ 2-‖z‖^(k-1) := by
  have m (i j : ℕ) (e : i ≤ j) := pow_le_pow_of_le_one (norm_nonneg z) hs.le e
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    by_cases h : k < d
    · rw [family,ite_eq_left h] at hp
      rcases hp with ⟨t,e⟩
      cases p with
      | nil => simp [endpoint];linarith [pow_le_one₀ (norm_nonneg z) hs.le (n := k-1)]
      | cons x p =>
        simp at e
        simp only [e.1,e.2.1,endpoint,List.map_singleton,List.sum_singleton,norm_pow]
        nlinarith only [pow_le_one₀ (norm_nonneg z) hs.le (n := k-1),
          pow_le_one₀ (norm_nonneg z) hs.le (n := k),
          mul_nonneg (pow_nonneg (norm_nonneg z) k) (norm_nonneg z)]
    obtain ⟨i,rfl⟩ : ∃ i, k = i+d := ⟨k-d,by omega⟩
    rw [split_family] at hp
    by_cases short : p.length ≤ (family d hd i).length
    · have pre := List.prefix_of_prefix_length_le hp (List.prefix_append _ _) short
      exact (ih i (by omega) pre).trans (sub_le_sub_left (m (i-1) (i+d-1) (by omega)) _)
    have pre := List.prefix_of_prefix_length_le (List.prefix_append _ _) hp (le_of_not_ge short)
    obtain ⟨v,rfl⟩ := pre
    have b := ih (i+1) (by omega) ((List.prefix_append_right_inj _).mp hp)
    rw [end_add,end_tile hd hz]
    apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (sub_nonneg.mpr hs.le)).trans
    rw [norm_pow]
    rw [Nat.add_sub_cancel] at b
    have u := m (i+1) (i+d-1) (by omega)
    rw [pow_succ] at u
    nlinarith only [u,b]

theorem complex_factor (hd : 2 ≤ d) (hz : z^d=z+1) (hs : ‖z‖ < 1)
    {k : ℕ} {w : List ℕ} (hw : w <:+: family d hd k) :
    ‖endpoint z w‖ ≤ 4/(1-‖z‖) := by
  obtain ⟨p,s,e⟩ := hw
  have hpw : p++w <+: family d hd k := ⟨s,by simpa [List.append_assoc] using e⟩
  have hp : p <+: family d hd k := (List.prefix_append _ _).trans hpw
  have x := complex_prefix hd hz hs hpw
  have y := complex_prefix hd hz hs hp
  rw [le_div_iff₀ (by linarith : 0 < 1-‖z‖)]
  have a : endpoint z w = endpoint z (p++w) - endpoint z p := by rw [end_add];ring
  rw [a]
  apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by linarith : 0 ≤ 1-‖z‖)).trans
  linarith [pow_nonneg (norm_nonneg z) (k-1)]

def wedge (z x y : ℂ) := (conj x * y).im / z.im
def pathArea (z : ℂ) : List ℕ → ℝ
  | [] => 0
  | i::w => wedge z (z^i) (endpoint z w) + pathArea z w

theorem area_sum (z : ℂ) (v w : List ℕ) :
    pathArea z (v++w) = pathArea z v + pathArea z w + wedge z (endpoint z v) (endpoint z w) := by
  induction v with
  | nil => simp [pathArea,endpoint,wedge]
  | cons i v ih =>
    rw [List.cons_append,pathArea,pathArea,ih,end_add]
    have e : endpoint z (i::v) = z^i + endpoint z v := by simp [endpoint]
    rw [e];simp only [wedge,map_add,add_mul,mul_add,Complex.add_im,add_div];ring

theorem wedge_eq (hi : 0 < z.im) (x : ℂ) : wedge z x (z*x) = ‖x‖^2 := by
  unfold wedge
  rw [show conj x * (z*x) = z * (x*conj x) by ring,Complex.mul_conj,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  field_simp
  ring

def nextWord (d : ℕ) (hd : 2 ≤ d) (n : ℕ) (w : List ℕ) :=
  w.flatMap fun i => family d hd (n+i)

theorem end_evolved (hd : 2 ≤ d) (hz : z^d=z+1) (n : ℕ) (w : List ℕ) :
    endpoint z (nextWord d hd n w) = z^n * endpoint z w := by
  induction w with
  | nil => simp [nextWord,endpoint]
  | cons i w ih =>
    change endpoint z (family d hd (n+i) ++ nextWord d hd n w) = _
    rw [end_add,end_tile hd hz,ih,pow_add]
    simp [endpoint,mul_add]

def orderDifference (d : ℕ) (hd : 2 ≤ d) (z : ℂ) (n : ℕ) (w : List ℕ) :=
  let u := nextWord d hd n w
  let v := nextWord d hd (n+1) w
  pathArea z (u++v) - pathArea z (v++u)

theorem contrast (hd : 2 ≤ d) (hz : z^d=z+1) (hi : 0 < z.im) (n : ℕ) (w : List ℕ) :
    orderDifference d hd z n w = 2 * (‖z‖^2)^n * ‖endpoint z w‖^2 := by
  unfold orderDifference
  dsimp only
  rw [area_sum,area_sum z (nextWord d hd (n+1) w),end_evolved hd hz,end_evolved hd hz,
    pow_succ',mul_assoc]
  have rev (x y : ℂ) : wedge z y x = -wedge z x y := by
    simp [wedge,Complex.mul_im];ring
  rw [rev (z^n*endpoint z w) (z*(z^n*endpoint z w)),wedge_eq hi,norm_mul,norm_pow,
    mul_pow,← pow_mul,← pow_mul,Nat.mul_comm n 2]
  ring

theorem weak_success (hd : 2 ≤ d) (hz : z^d=z+1) (hi : 0 < z.im) (hs : ‖z‖ < 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ k : ℕ, ∀ w : List ℕ, w <:+: family d hd k →
      |orderDifference d hd z n w| < ε := by
  have f : Tendsto (fun n : ℕ => 2 * (‖z‖^2)^n * (4/(1-‖z‖))^2) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ‖z‖)
      (pow_lt_one₀ (norm_nonneg _) hs (by decide : (2:ℕ) ≠ 0))).const_mul 2).mul_const
        ((4/(1-‖z‖))^2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (f.eventually (gt_mem_nhds he))
  refine ⟨N,fun n hn k w hw => ?_⟩
  rw [contrast hd hz hi,abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (complex_factor hd hz hs hw) _) (by positivity)) (hN n hn)

theorem complex_failure (hd : 4 ≤ d) (hz : z^d=z+1) (hi : 0 < z.im)
    (N : ℕ) (K : ℝ) : ∃ n ≥ N,
      K < |pathArea z (family d (by omega) (n+d)) -
        ((family d (by omega) (n+1)).length : ℝ)| := by
  have h : 2 ≤ d := by omega
  let L := fun k => ((family d h k).length : ℝ)
  let A := fun k => pathArea z (family d h k)
  have l : Lengths d L := by
    constructor
    · intro j hj;unfold L; rw [family,ite_eq_left hj];simp
    · intro n;simp [L,split_family]
  have a : Areas d A 1 (‖z‖^2) := by
    constructor
    · intro j hj;unfold A; rw [family,ite_eq_left hj];simp [pathArea,wedge,endpoint]
    · intro n
      unfold A
      rw [split_family,area_sum,end_tile h hz,end_tile h hz,pow_succ',wedge_eq hi,norm_pow,
        one_mul,← pow_mul,← pow_mul,Nat.mul_comm n 2]
  exact unbounded hd l a N K

theorem fading_with_unbounded_error (hd : 5 ≤ d) :
    ∃ z : ℂ, z^d=z+1 ∧ 0 < z.im ∧ ‖z‖ < 1 ∧
      (∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ k : ℕ, ∀ w : List ℕ, w <:+: family d (by omega) k →
        |orderDifference d (by omega) z n w| < ε) ∧
      (∀ N : ℕ, ∀ K : ℝ, ∃ n ≥ N, K < |pathArea z (family d (by omega) (n+d)) -
        ((family d (by omega) (n+1)).length : ℝ)|) := by
  obtain ⟨z,hz,hi,hs⟩ := inside_pair hd
  exact ⟨z,hz,hi,hs,fun _ he => weak_success (by omega) hz hi hs he,
    complex_failure (by omega) hz hi⟩

end
end PDT.ClockSelection
