module
public import SupplyBoundary

@[expose] public section

namespace PDT.Space
noncomputable section
open Filter Topology ClockSelection
open Recovery (Plastic)
open PadovanArea (arithmetic Q)
variable {d : ℕ} {r : ℝ}

/-- Euclidean wire length. The product norm on pairs would be the wrong norm. -/
def pt (x : Plane) : ℂ := ⟨x.1,x.2⟩
def wire (x : Plane) := ‖pt x‖
def bill (x y : Plane) := (wire x + wire y + wire (x+y))/2

/-- At 0, x, x+y no one of the three copies is free given the other two. -/
def Essential (x y : Plane) :=
  wire x < bill x y ∧ wire y < bill x y ∧ wire (x+y) < bill x y

theorem wire_sq (x : Plane) : wire x ^ 2 = x.1^2+x.2^2 := by
  rw [wire,Complex.sq_norm,Complex.normSq_apply,pow_two,pow_two]
  rfl

theorem bill_bounds (x y : Plane) :
    wire x ≤ bill x y ∧ wire y ≤ bill x y ∧ wire (x+y) ≤ bill x y ∧
    bill x y ≤ wire x + wire y := by
  have p : pt (x+y) = pt x + pt y := rfl
  unfold bill wire
  rw [p]
  have a := norm_add_le (pt x) (pt y)
  have b := norm_sub_le (pt x+pt y) (pt y)
  have c := norm_sub_le (pt x+pt y) (pt x)
  rw [add_sub_cancel_right] at b
  rw [add_sub_cancel_left] at c
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- Heron's identity in one-bit prices. -/
theorem price_heron (x y : Plane) :
    4 * bill x y * (bill x y - wire x) * (bill x y - wire y) *
      (bill x y - wire (x+y)) = det x y ^ 2 := by
  have expand (a b c : ℝ) : 4 * ((a+b+c)/2) * ((a+b+c)/2-a) * ((a+b+c)/2-b) *
      ((a+b+c)/2-c) = a^2*b^2-((c^2-a^2-b^2)/2)^2 := by ring
  unfold bill
  rw [expand,wire_sq,wire_sq,wire_sq]
  simp only [Prod.fst_add,Prod.snd_add,det]
  ring

theorem essential_iff (x y : Plane) : Essential x y ↔ det x y ≠ 0 := by
  have a : 0 ≤ wire x := norm_nonneg _
  obtain ⟨p,q,r,_⟩ := bill_bounds x y
  have e := price_heron x y
  constructor
  · rintro ⟨f,g,h⟩
    have j := lt_of_le_of_lt a f
    have k := sub_pos.mpr f
    have l := sub_pos.mpr g
    have m := sub_pos.mpr h
    have t : 0 < det x y ^ 2 := by rw [←e];positivity
    intro v
    simp [v] at t
  intro b
  have u : det x y^2 ≠ 0 := pow_ne_zero 2 b
  rw [←e] at u
  exact ⟨p.lt_of_ne (by intro k;rw [k,sub_self] at u;simp at u),
    q.lt_of_ne (by intro k;rw [k,sub_self] at u;simp at u),
    r.lt_of_ne (by intro k;rw [k,sub_self] at u;simp at u)⟩

def site (d : ℕ) (hd : 2 ≤ d) (v : Steps) (n : ℕ) := finish v (family d hd n)
def BoundedBill (d : ℕ) (hd : 2 ≤ d) (v : Steps) :=
  ∃ K : ℝ, ∀ n, bill (site d hd v n) (site d hd v (n+1)) ≤ K
def UsefulOnce (d : ℕ) (hd : 2 ≤ d) (v : Steps) :=
  ∃ n, Essential (site d hd v n) (site d hd v (n+1))

theorem site_init (hd : 2 ≤ d) (v : Steps) (i : ℕ) (hi : i < d) :
    site d hd v i = v i := by rw [site,family,ite_eq_left hi];simp [finish]

theorem wire_coords {x : Plane} {K : ℝ} (h : wire x ≤ K) : |x.1| ≤ K ∧ |x.2| ≤ K :=
  ⟨(Complex.abs_re_le_norm (pt x)).trans h,(Complex.abs_im_le_norm (pt x)).trans h⟩

theorem bounded_sites (hd : 2 ≤ d) {v : Steps} (b : BoundedBill d hd v) :
    ∃ K : ℝ, ∀ i j, |det (site d hd v i) (site d hd v j)| ≤ K := by
  obtain ⟨K,h⟩ := b
  have c (n : ℕ) := wire_coords ((bill_bounds _ _).1.trans (h n))
  exact ⟨2*K*K,fun i j => cross_est (c i).1 (c i).2 (c j).1 (c j).2⟩

/-- Every bounded placement for the two-letter recurrence has a free copy at every tick. -/
theorem golden_free {v : Steps} (b : BoundedBill 2 (by decide) v) :
    ¬UsefulOnce 2 (by decide) v := by
  let V := site 2 (by decide) v
  obtain ⟨K,h⟩ := bounded_sites _ b
  have t : ∀ n : ℕ, V (n+2) = V n + V (n+1) := (exact_tiles (by decide : 2 ≤ 2) v).vectors
  let a := det (V 0) (V 1)
  have z (n : ℕ) : det (V 0) (V n) = (Nat.fib n:ℝ)*a := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases p : n < 2
      · interval_cases n <;> simp [a,det]
        ring
      obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
      have s (x y z : Plane) : det x (y+z) = det x y + det x z := by simp [det]; ring
      rw [t,s,ih j (by omega),ih (j+1) (by omega),Nat.fib_add_two,Nat.cast_add,add_mul]
  rintro ⟨n,p⟩
  have hne : a ≠ 0 := by
    intro e
    have r := (essential_iff _ _).mp p
    apply r
    have q : Scales V (-1) := golden_scales (exact_tiles (by decide : 2 ≤ 2) v)
    exact (scale_pow q n).trans (by change a * _ = 0;rw [e,zero_mul])
  have l (i : ℕ) : i ≤ Nat.fib (i+2) := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [show i+1+2=i+2+1 by omega,show i+2+1=i+1+2 by omega,Nat.fib_add_two]
      have := Nat.fib_pos.mpr (show 0 < i+1 by omega)
      change i+1 ≤ Nat.fib (i+1) + Nat.fib (i+2)
      omega
  obtain ⟨j,uj⟩ := exists_nat_gt (K/|a|)
  have f : K < (Nat.fib (j+2) : ℝ)*|a| :=
    (div_lt_iff₀ (abs_pos.mpr hne)).mp (lt_of_lt_of_le uj (by exact_mod_cast l j))
  have g : |det (V 0) (V (j+2))| ≤ K := h 0 _
  rw [z,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at g
  exact f.not_ge g

theorem wire_box (x : Plane) (K : ℝ) (f : |x.1| ≤ K) (h : |x.2| ≤ K) :
    wire x ≤ 2*K := by
  have t := le_trans (abs_nonneg _) f
  have a := sq_le_sq.mpr (f.trans (le_abs_self _))
  have b := sq_le_sq.mpr (h.trans (le_abs_self _))
  exact le_of_sq_le_sq (by rw [wire_sq];nlinarith [sq_nonneg K]) (by positivity)

theorem cubic_bill (hr : Plastic r) : BoundedBill 3 (by decide) (steps r) := by
  have c (n : ℕ) : wire (site 3 (by decide) (steps r) n) ≤ 2*40 := by
    rw [site,same_family,cubic_end]
    have a (k : ℕ) : |OrderRecord.vy r (ClockSelection.W k)| ≤ 40 := by
      have m := (factor_bounds hr (List.infix_refl (ClockSelection.W k))).2 0
      simpa using m
    apply wire_box
    · have e := a (n+1)
      rw [wnext] at e
      exact e
    exact a n
  exact ⟨160,fun n => (bill_bounds _ _).2.2.2.trans (by linarith [c n,c (n+1)])⟩

theorem cubic_useful (_hr : Plastic r) : UsefulOnce 3 (by decide) (steps r) := by
  refine ⟨0,(essential_iff _ _).mpr ?_⟩
  rw [site_init _ _ 0 (by decide),site_init _ _ 1 (by decide)]
  simp [steps,det]

theorem price_selects (hd : 2 ≤ d) (A : ∀ m, TapSystem (LegalWords d hd m)) :
    UniformSupply hd A ∧ (∃ v, BoundedBill d hd v ∧ UsefulOnce d hd v) ↔ d = 3 := by
  rw [supply_degrees]
  constructor
  · rintro ⟨(e|e),v,b,u⟩
    · subst d;exact False.elim (golden_free b u)
    exact e
  intro e
  subst d
  obtain ⟨r,hr⟩ := FamilyBoundaries.family_root_exists (by decide : 2 ≤ 3)
  exact ⟨Or.inr rfl,steps r,cubic_bill hr,cubic_useful hr⟩


/-- All entries are functions of wire prices for sites 0 and the indicated steps. -/
def gramQuote (x y : Plane) := (wire x ^ 2 + wire y ^ 2 - wire (x-y) ^ 2)/2

theorem quote_dot (x y : Plane) : gramQuote x y = x.1*y.1 + x.2*y.2 := by
  rw [gramQuote,wire_sq,wire_sq,wire_sq]
  simp only [Prod.fst_sub,Prod.snd_sub]
  ring

def minorQuote (a b x y : Plane) :=
  gramQuote a x * gramQuote b y - gramQuote a y * gramQuote b x

theorem quote_det (a b x y : Plane) :
    minorQuote a b x y = det a b * det x y := by
  simp only [minorQuote,quote_dot,det]
  ring

def tariff (v : Steps) (i j : ℕ) :=
  minorQuote (v 0) (v 1) (v i) (v j) / minorQuote (v 0) (v 1) (v 0) (v 1)

theorem tariff_div {v : Steps} (h : det (v 0) (v 1) ≠ 0) (i j : ℕ) :
    tariff v i j = det (v i) (v j) / det (v 0) (v 1) := by
  simp only [tariff,quote_det]
  field_simp

theorem cubic_prices (hr : Plastic r) {v : Steps} (b : BoundedBill 3 (by decide) v)
    (u : UsefulOnce 3 (by decide) v) :
    det (v 0) (v 1) ≠ 0 ∧ tariff v 0 1 = 1 ∧ tariff v 1 2 = 1/r ∧ tariff v 2 0 = r := by
  let V := site 3 (by decide) v
  have t := exact_tiles (by decide : 2 ≤ 3) v
  obtain ⟨K,hK⟩ := bounded_sites _ b
  have s : Scales V (Q r) := forced_rate hr t (N:=0) (K:=K) (fun n _ => hK n (n+1))
  have v0 : V 0 = v 0 := site_init _ _ _ (by decide)
  have v1 : V 1 = v 1 := site_init _ _ _ (by decide)
  have v2 : V 2 = v 2 := site_init _ _ _ (by decide)
  have nz : det (v 0) (v 1) ≠ 0 := by
    obtain ⟨n,hn⟩ := u
    have ne : det (V n) (V (n+1)) ≠ 0 := (essential_iff _ _).mp hn
    rw [scale_pow s,v0,v1] at ne
    exact left_ne_zero_of_mul ne
  have e : det (v 1) (v 2) = Q r * det (v 0) (v 1) := by
    simpa only [v0,v1,v2] using s 0
  have f : det (v 2) (v 0) = r * det (v 0) (v 1) := by
    have g : det (v 2) (v 0 + v 1) = Q r * det (v 1) (v 2) := by
      have m : V 3 = V 0 + V 1 := t.vectors 0
      simpa only [m,v0,v1,v2] using s 1
    have k : det (v 2) (v 0+v 1) = det (v 2) (v 0) - det (v 1) (v 2) := by simp [det];ring
    rw [k,e] at g
    unfold Q at g e
    linear_combination g + r * det (v 0) (v 1) * hr.2
  rw [tariff_div nz,tariff_div nz,tariff_div nz,div_self nz,e,f,mul_div_cancel_right₀ _ nz,
    mul_div_cancel_right₀ _ nz]
  refine ⟨nz,rfl,?_,rfl⟩
  apply (eq_div_iff (by linarith [hr.1] : r ≠ 0)).mpr
  rw [mul_comm]
  exact (arithmetic hr).2.2.1

theorem price_kernel (hr : Plastic r) {v : Steps} (b : BoundedBill 3 (by decide) v)
    (u : UsefulOnce 3 (by decide) v) {i j : ℕ} (hi : i < 3) (hj : j < 3) :
    tariff v i j = det (steps r i) (steps r j) := by
  obtain ⟨nz,x,y,z⟩ := cubic_prices hr b u
  have rev (a b : ℕ) : tariff v a b = -tariff v b a := by
    rw [tariff_div nz,tariff_div nz]
    unfold det;ring
  have diag (a : ℕ) : tariff v a a = 0 := by linarith [rev a a]
  have q : 1/r = r^2-1 := by
    apply (div_eq_iff (by linarith [hr.1] : r ≠ 0)).mpr
    linear_combination -hr.2
  have a := rev 1 0
  have c := rev 2 1
  have e := rev 0 2
  rw [x] at a
  rw [y] at c
  rw [z] at e
  interval_cases i <;> interval_cases j <;>
    simp [steps,det,diag,x,y,z,a,c,e,q] <;> ring

def wireRecord (v : Steps) : Tape → ℝ
  | [] => 0
  | i::w => (w.map (tariff v i)).sum + wireRecord v w

theorem wire_identity (hr : Plastic r) {v : Steps} (b : BoundedBill 3 (by decide) v)
    (u : UsefulOnce 3 (by decide) v) (w : Tape) (hw : ∀ i ∈ w, i < 3) :
    wireRecord v w = area2 (steps r) w := by
  have row (i : ℕ) (hi : i < 3) (t : Tape) (ht : ∀ j ∈ t, j < 3) :
      (t.map (tariff v i)).sum = det (steps r i) (finish (steps r) t) := by
    induction t with
    | nil => simp [finish,det]
    | cons j t ih =>
      have hj := ht j (by simp)
      have p := ih (fun k h => ht k (by simp [h]))
      rw [List.map_cons,List.sum_cons,p,price_kernel hr b u hi hj]
      simp only [finish,List.map_cons,List.sum_cons,det,Prod.fst_add,Prod.snd_add]
      ring
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hh : ∀ j ∈ w, j < 3 := fun j h => hw j (by simp [h])
    rw [wireRecord,area2,ih hh,row i (hw i (by simp)) w hh]

def ReadsLengths (d : ℕ) (hd : 2 ≤ d) (v : Steps) :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ w : Tape, Legal d hd w →
    let x := nextWord d hd n w
    let y := nextWord d hd (n+1) w
    |wireRecord v (x++y) - (target d hd n w : ℝ)| < ε ∧
    |wireRecord v (y++x) - (target d hd n w : ℝ)| < ε

theorem price_recovery (hd : 2 ≤ d) (A : ∀ m, TapSystem (LegalWords d hd m))
    (ha : UniformSupply hd A) {v : Steps} (b : BoundedBill d hd v)
    (u : UsefulOnce d hd v) : ReadsLengths d hd v := by
  have k := (price_selects hd A).mp ⟨ha,v,b,u⟩
  subst d
  obtain ⟨r,hr⟩ := FamilyBoundaries.family_root_exists (by decide : 2 ≤ 3)
  intro ε he
  obtain ⟨N,hN⟩ := cubic_stable hr ε he
  refine ⟨N,fun n hn w hw => ?_⟩
  have h (a : ℕ) : ∀ i ∈ nextWord 3 hd a w, i < 3 := by
    intro i hi
    obtain ⟨j,_,t⟩ := List.mem_flatMap.mp hi
    exact alphabet hd (a+j) i t
  have e (a b' : ℕ) : wireRecord v (nextWord 3 hd a w ++ nextWord 3 hd b' w) =
      area2 (steps r) (nextWord 3 hd a w ++ nextWord 3 hd b' w) := by
    apply wire_identity hr b u
    intro i hi
    exact (List.mem_append.mp hi).elim (h a i) (h b' i)
  dsimp only
  rw [e,e]
  exact hN n hn w hw


/-- A price observable of three shared locations and their three two-site restrictions. -/
def statistic (x y : Plane) :=
  4 * bill x y * (bill x y - wire x) * (bill x y - wire y) * (bill x y - wire (x+y))

def sample (d : ℕ) (hd : 2 ≤ d) (v : Steps) (n : ℕ) :=
  statistic (site d hd v n) (site d hd v (n+1))

theorem golden_constant (v : Steps) (n : ℕ) :
    sample 2 (by decide) v (n+1) = sample 2 (by decide) v n := by
  have s : Scales (site 2 (by decide) v) (-1) := golden_scales (exact_tiles (by decide) v)
  unfold sample statistic
  rw [price_heron,price_heron,s n]
  ring

theorem cubic_ratio (hr : Plastic r) {v : Steps} (b : BoundedBill 3 (by decide) v)
    (u : UsefulOnce 3 (by decide) v) (n : ℕ) :
    0 < sample 3 (by decide) v n ∧
    Real.sqrt (sample 3 (by decide) v n / sample 3 (by decide) v (n+1)) = r := by
  obtain ⟨K,hK⟩ := bounded_sites _ b
  have s : Scales (site 3 (by decide) v) (Q r) :=
    forced_rate hr (exact_tiles (by decide) v) (N:=0) (K:=K) (fun i _ => hK i (i+1))
  have t (k : ℕ) : sample 3 (by decide) v k = (det (v 0) (v 1) * Q r ^ k)^2 := by
    unfold sample statistic
    rw [price_heron,scale_pow s,site_init _ _ 0 (by decide),site_init _ _ 1 (by decide)]
  have ne := (cubic_prices hr b u).1
  have hp := (arithmetic hr).1
  have p (k : ℕ) : 0 < (det (v 0) (v 1) * Q r ^ k)^2 :=
    sq_pos_of_ne_zero (mul_ne_zero ne (pow_ne_zero _ hp.ne'))
  rw [t n,t (n+1)]
  refine ⟨p n,?_⟩
  have h : (det (v 0) (v 1) * Q r ^ n)^2 / (det (v 0) (v 1) * Q r ^ (n+1))^2 = r^2 := by
    apply (div_eq_iff (p _).ne').mpr
    rw [← mul_pow,pow_succ (Q r) n]
    congr 1
    linear_combination -(det (v 0) (v 1) * Q r ^ n) * (arithmetic hr).2.2.1
  rw [h,Real.sqrt_sq (by linarith [hr.1])]

/-- A concrete nonzero bounded counterexample when a redundant copy is permitted. -/
def goldenLine (i : ℕ) : Plane := (Real.goldenConj^i,0)

theorem golden_site (n : ℕ) : site 2 (by decide) goldenLine n = goldenLine n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases t : n < 2
    · exact site_init _ _ n t
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    have e : site 2 (by decide) goldenLine (k+2) =
        site 2 (by decide) goldenLine k + site 2 (by decide) goldenLine (k+1) :=
      (exact_tiles (by decide) goldenLine).vectors k
    rw [e,ih k (by omega),ih (k+1) (by omega)]
    ext <;> simp [goldenLine,pow_succ]
    linear_combination -(Real.goldenConj^k) * Real.goldenConj_sq

theorem golden_exact_price (n : ℕ) :
    bill (site 2 (by decide) goldenLine n) (site 2 (by decide) goldenLine (n+1)) =
      |Real.goldenConj|^n ∧
    wire (site 2 (by decide) goldenLine n) = |Real.goldenConj|^n := by
  have w (j : ℕ) : wire (site 2 (by decide) goldenLine j) = |Real.goldenConj|^j := by
    rw [golden_site,wire]
    change ‖((Real.goldenConj^j:ℝ):ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_pow]
  have t : site 2 (by decide) goldenLine (n+2) =
      site 2 (by decide) goldenLine n + site 2 (by decide) goldenLine (n+1) :=
    (exact_tiles (by decide) goldenLine).vectors n
  rw [bill,←t,w,w,w,abs_of_neg Real.goldenConj_neg,pow_add,pow_succ]
  constructor
  · linear_combination ((-Real.goldenConj)^n/2) * Real.goldenConj_sq
  rfl

theorem golden_control (A : ∀ m, TapSystem (LegalWords 2 (by decide) m)) :
    UniformSupply (by decide) A ∧ BoundedBill 2 (by decide) goldenLine ∧
    (∀ n, 0 < bill (site 2 (by decide) goldenLine n) (site 2 (by decide) goldenLine (n+1))) ∧
    Tendsto (fun n => bill (site 2 (by decide) goldenLine n)
       (site 2 (by decide) goldenLine (n+1))) atTop (𝓝 0) ∧
    ¬(∃ v, Stable 2 (by decide) v) := by
  have k : |Real.goldenConj| < 1 := by
    rw [abs_of_neg Real.goldenConj_neg];linarith [Real.neg_one_lt_goldenConj]
  have e := fun n => (golden_exact_price n).1
  refine ⟨(supply_degrees _ A).mpr (Or.inl rfl),⟨1,fun n => ?_⟩,fun n => ?_,?_,?_⟩
  · rw [e];exact pow_le_one₀ (abs_nonneg _) k.le
  · rw [e];exact pow_pos (abs_pos.mpr Real.goldenConj_ne_zero) _
  · simp_rw [e];exact tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) k
  intro p
  have := above_two (by decide : 2 ≤ 2) p
  omega


/-- One rule for every d. r is the family root. L_i are unscaled tile lengths. -/
def deviation (d : ℕ) (hd : 2 ≤ d) (r : ℝ) (i : ℕ) :=
  sizeAt d hd (i+1) - r * sizeAt d hd i

def observedSteps (d : ℕ) (hd : 2 ≤ d) (r : ℝ) : Steps :=
  fun i => (deviation d hd r i,deviation d hd r (i+1))

theorem observed_sites (hd : 2 ≤ d) (r : ℝ) (n : ℕ) :
    site d hd (observedSteps d hd r) n = observedSteps d hd r n := by
  have y (i : ℕ) : deviation d hd r (i+d) = deviation d hd r i + deviation d hd r (i+1) := by
    unfold deviation
    rw [show i+d+1=i+1+d by omega,(sizes hd).step (i+1),(sizes hd).step i]
    ring
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases l : n < d
    · exact site_init _ _ _ l
    obtain ⟨k,rfl⟩ : ∃ k, n=k+d := ⟨n-d,by omega⟩
    have e : site d hd (observedSteps d hd r) (k+d) =
        site d hd (observedSteps d hd r) k + site d hd (observedSteps d hd r) (k+1) :=
      (exact_tiles hd (observedSteps d hd r)).vectors k
    rw [e,ih k (by omega),ih (k+1) (by omega)]
    unfold observedSteps
    rw [show k+d+1=k+1+d by omega,y k,y (k+1)]
    rfl

theorem residual_mode (hr : Plastic r) :
    Recovery.Mode r (deviation 3 (by decide) r) := by
  intro n
  unfold deviation
  rw [(sizes (by decide : 2 ≤ 3)).step n]
  linear_combination -(sizeAt 3 (by decide) n) * hr.2

theorem measured_cubic (hr : Plastic r) :
    BoundedBill 3 (by decide) (observedSteps 3 (by decide) r) ∧
    Essential (observedSteps 3 (by decide) r 0) (observedSteps 3 (by decide) r 1) := by
  let f := deviation 3 (by decide) r
  let K := |f 0| + |f 1| + |f 2| + |f 3|
  have init : ∀ i < 4, |f i| ≤ K := by
    intro i hi
    unfold K
    interval_cases i <;> linarith only [abs_nonneg (f 0),abs_nonneg (f 1),
      abs_nonneg (f 2),abs_nonneg (f 3)]
  have z := Recovery.four_forever hr (residual_mode hr) init
  constructor
  · refine ⟨2*K+2*K,fun n => ?_⟩
    rw [observed_sites,observed_sites]
    exact (bill_bounds _ _).2.2.2.trans (add_le_add (wire_box _ K (z n) (z (n+1)))
      (wire_box _ K (z (n+1)) (z (n+2))))
  rw [essential_iff]
  have p := sizes (by decide : 2 ≤ 3)
  have a : sizeAt 3 (by decide) 3 = 2 := by
    rw [p.step 0,p.init 0 (by decide),p.init 1 (by decide)]
    norm_num
  change (sizeAt 3 (by decide) 1-r*sizeAt 3 (by decide) 0) *
    (sizeAt 3 (by decide) 3-r*sizeAt 3 (by decide) 2) -
    (sizeAt 3 (by decide) 2-r*sizeAt 3 (by decide) 1) *
    (sizeAt 3 (by decide) 2-r*sizeAt 3 (by decide) 1) ≠ 0
  rw [a,p.init 0 (by decide),p.init 1 (by decide),p.init 2 (by decide)]
  intro k
  linarith [hr.1]

theorem golden_terminal_free (n : ℕ) :
    let v := observedSteps 2 (by decide) Real.goldenRatio
    bill (v n) (v (n+1)) = wire (v n) := by
  let v := observedSteps 2 (by decide) Real.goldenRatio
  let a := Real.goldenConj
  have e (i : ℕ) : pt (v i) = (a:ℂ)^i * pt (v 0) := by
    have u (j : ℕ) : deviation 2 (by decide) Real.goldenRatio j = a^(j+1) := golden_shift j
    simp only [v,observedSteps,pt,u]
    rw [← Complex.ofReal_pow]
    apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,pow_succ,pow_zero] <;> ring
  have w (i : ℕ) : wire (v i) = |a|^i * wire (v 0) := by
    unfold wire
    rw [e i,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  have t : v (n+2) = v n + v (n+1) := by
    have q : site 2 (by decide) v (n+2) =
        site 2 (by decide) v n + site 2 (by decide) v (n+1) :=
      (exact_tiles (by decide) v).vectors n
    simpa only [v,observed_sites] using q
  change bill (v n) (v (n+1)) = wire (v n)
  rw [bill,←t,w n,w (n+1),w (n+2),abs_of_neg (show a < 0 from Real.goldenConj_neg),
    pow_add (-a) n 2,pow_succ (-a) n]
  have h : a^2 = a+1 := Real.goldenConj_sq
  linear_combination ((-a)^n*wire (v 0)/2)*h

/-- Only one strict increase is required for these canonically observed steps. -/
def PaidEndpoint (d : ℕ) (hd : 2 ≤ d) (r : ℝ) :=
  let v := observedSteps d hd r
  ∃ n, wire (v n) < bill (v n) (v (n+1))

theorem single_price_test (hd : 2 ≤ d) (A : ∀ m, TapSystem (LegalWords d hd m))
    (hr : 1 < r) (eq : r^d = r+1) :
    UniformSupply hd A ∧ PaidEndpoint d hd r ↔ d = 3 := by
  rw [supply_degrees]
  constructor
  · rintro ⟨(h|h),p⟩
    · subst d
      have e : r = Real.goldenRatio := by
        obtain ⟨q,_,f⟩ := FamilyBoundaries.family_root_exists_unique (by decide : 2 ≤ 2)
        exact (f r ⟨hr,eq⟩).trans (f _ ⟨Real.one_lt_goldenRatio,Real.goldenRatio_sq⟩).symm
      subst r
      obtain ⟨n,k⟩ := p
      exact False.elim (k.ne (golden_terminal_free n).symm)
    exact h
  rintro rfl
  exact ⟨Or.inr rfl,0,(measured_cubic ⟨hr,eq⟩).2.1⟩

theorem observed_recovery (hd : 2 ≤ d) (A : ∀ m, TapSystem (LegalWords d hd m))
    (hr : 1 < r) (eq : r^d = r+1) (h : UniformSupply hd A) (p : PaidEndpoint d hd r) :
    ReadsLengths d hd (observedSteps d hd r) := by
  have e := (single_price_test hd A hr eq).mp ⟨h,p⟩
  subst d
  obtain ⟨b,u⟩ := measured_cubic (r:=r) ⟨hr,eq⟩
  apply price_recovery _ A h b
  refine ⟨0,?_⟩
  rw [observed_sites,observed_sites]
  exact u

end
end PDT.Space
