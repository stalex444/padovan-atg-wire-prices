module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/- A real, unforced, stable Padovan mode. A read is one recurrence step.
   The letter O means the observation lies in the closed band [-1,1]. -/
namespace PDT.Recovery

def Plastic (r : ℝ) : Prop := 1 < r ∧ r^3 = r + 1

def Mode (r : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ n, x (n+2) = -(r^2-1) * x n - r * x (n+1)

def Padovan (x : ℕ → ℝ) : Prop := ∀ n, x (n+3) = x n + x (n+1)

theorem box {r : ℝ} (h : Plastic r) :
    1.324 < r ∧ r < 1.325 ∧ 0.754 < r^2-1 ∧ r^2-1 < 0.756 := by
  obtain ⟨hr, he⟩ := h
  have lo : 1.324 < r := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ r^2 + 1.324*r + 1.324^2 - 1 by nlinarith [sq_nonneg r])]
  have hi : r < 1.325 := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ r^2 + 1.325*r + 1.325^2 - 1 by nlinarith [sq_nonneg r])]
  exact ⟨lo,hi,by nlinarith,by nlinarith⟩

theorem padovan {r : ℝ} {x : ℕ → ℝ} (h : Plastic r) (hx : Mode r x) : Padovan x := by
  intro n
  have he := h.2
  rw [show n + 3 = (n + 1) + 2 from rfl, hx (n+1), show n+1+1 = n+2 from rfl, hx n]
  linear_combination x n * he

theorem bridge {x : ℕ → ℝ} (hp : Padovan x) (n : ℕ) :
    2*x (n+4) = x (n+7) - x n ∧ 2*x (n+5) = x (n+7) + x n := by
  constructor <;> linarith only [hp n, hp (n+1), hp (n+2), hp (n+4)]

theorem midpoint {x : ℕ → ℝ} (hp : Padovan x) (n : ℕ) (l u : ℝ)
    (ha : l ≤ x n ∧ x n ≤ u) (hb : l ≤ x (n+7) ∧ x (n+7) ≤ u) :
    l ≤ x (n+5) ∧ x (n+5) ≤ u := by
  constructor <;> linarith [(bridge hp n).2]

theorem four_identity {r : ℝ} {x : ℕ → ℝ} (h : Plastic r) (hx : Mode r x) (n : ℕ) :
    x (n+4) = -(r^2-r) * x n - (r-1)*x (n+3) := by
  have p := padovan h hx
  change x ((n+1)+3) = _
  rw [p (n+1), p n, show n+1+1 = n+2 from rfl, hx n]
  ring

theorem contract {r : ℝ} {x : ℕ → ℝ} (h : Plastic r) (hx : Mode r x) (n : ℕ)
    {t : ℝ} (a : |x n| ≤ t) (b : |x (n+3)| ≤ t) :
    |x (n+4)| ≤ (r^2-1)*t := by
  have hr := h.1
  have hu : 0 ≤ r^2-r := by nlinarith
  have hv : 0 ≤ r-1 := by linarith
  rw [four_identity h hx n]
  obtain ⟨al,au⟩ := abs_le.mp a
  obtain ⟨bl,bu⟩ := abs_le.mp b
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left au hu, mul_le_mul_of_nonneg_left bu hv]
  · linarith only [mul_le_mul_of_nonneg_left al hu, mul_le_mul_of_nonneg_left bl hv]

theorem four_forever {r : ℝ} {x : ℕ → ℝ} (h : Plastic r) (hx : Mode r x)
    {t : ℝ} (start : ∀ i < 4, |x i| ≤ t) (n : ℕ) : |x n| ≤ t := by
  have ht := le_trans (abs_nonneg _) (start 0 (by decide))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 4
    · exact start n small
    obtain ⟨m,rfl⟩ : ∃ m, n = m + 4 := ⟨n-4,by omega⟩
    exact (contract h hx m (ih m (by omega)) (ih (m+3) (by omega))).trans
      (mul_le_of_le_one_left ht (by linarith [(box h).2.2.2]))

end PDT.Recovery

namespace PDT.Recovery

noncomputable def run (r a b : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | n+2 => -(r^2-1) * run r a b n - r * run r a b (n+1)

theorem run_mode (r a b : ℝ) : Mode r (run r a b) := by
  intro n
  rw [run]

def Flag (z : ℝ) (o : Bool) : Prop :=
  if o then -1 ≤ z ∧ z ≤ 1 else z < -1 ∨ 1 < z

def Four (r : ℝ) (i j k l : Bool) : Prop :=
  ∃ a b : ℝ, Flag a i ∧ Flag b j ∧ Flag (-(r^2-1)*a-r*b) k ∧ Flag (a+b) l

theorem four_iff {r : ℝ} (h : Plastic r) (i j k l : Bool) :
    Four r i j k l ↔ ∃ x, Mode r x ∧ Flag (x 0) i ∧ Flag (x 1) j ∧
      Flag (x 2) k ∧ Flag (x 3) l := by
  constructor
  · rintro ⟨a,b,ha,hb,hc,hd⟩
    refine ⟨run r a b,run_mode r a b,?_,?_,?_,?_⟩
    · simpa [run] using ha
    · simpa [run] using hb
    · simpa [run] using hc
    · rw [show 3 = 0+3 from rfl, padovan h (run_mode r a b) 0]
      simpa [run] using hd
  · rintro ⟨x,hx,ha,hb,hc,hd⟩
    exact ⟨x 0,x 1,ha,hb,by rw [← hx 0]; exact hc,by rw [← padovan h hx 0]; exact hd⟩

theorem no_OXOX {r : ℝ} (h : Plastic r) : ¬ Four r true false true false := by
  rintro ⟨a,b,ha,hb,hc,hd⟩
  simp only [Flag, ite_true, Bool.false_eq_true, ite_false] at ha hb hc hd
  obtain ⟨lo,hi,lq,hq⟩ := box h
  have q : 0 ≤ r^2-1 := by linarith
  rcases hb with hb|hb <;> rcases hd with hd|hd
  · have hg : (r^2-1)*(a+b) ≤ -(r^2-1) := by
      simpa using mul_le_mul_of_nonneg_left hd.le q
    have ht := mul_le_mul_of_nonneg_left hb.le (show 0 ≤ r-(r^2-1) by linarith)
    linarith
  · linarith
  · linarith
  · have hg := mul_le_mul_of_nonneg_left hd.le q
    have ht := mul_le_mul_of_nonneg_left hb.le (show 0 ≤ r-(r^2-1) by linarith)
    linarith

theorem no_XOXO {r : ℝ} (h : Plastic r) : ¬ Four r false true false true := by
  rintro ⟨a,b,ha,hb,hc,hd⟩
  simp only [Flag, ite_true, Bool.false_eq_true, ite_false] at ha hb hc hd
  obtain ⟨lo,hi,lq,hq⟩ := box h
  have q : 0 ≤ r^2-1 := by linarith
  have p : 0 ≤ r-(r^2-1) := by linarith
  have elt := mul_le_mul_of_nonneg_left hd.1 q
  have egt := mul_le_mul_of_nonneg_left hd.2 q
  have blt := mul_le_mul_of_nonneg_left hb.1 p
  have bgt := mul_le_mul_of_nonneg_left hb.2 p
  rcases ha with ha|ha
  · have g := mul_le_mul_of_nonneg_left (show 0 ≤ b by linarith) p
    have f := mul_le_mul_of_nonneg_left (show a+b ≤ 0 by linarith) q
    rcases hc with hc|hc <;> linarith
  · have g := mul_le_mul_of_nonneg_left (show b ≤ 0 by linarith) p
    have f := mul_le_mul_of_nonneg_left (show 0 ≤ a+b by linarith) q
    rcases hc with hc|hc <;> linarith

set_option maxHeartbeats 1500000 in
theorem classify_four {r : ℝ} (h : Plastic r) (i j k l : Bool) :
    Four r i j k l ↔ (i = j ∨ j = k ∨ k = l) := by
  obtain ⟨lo,hi,lq,hq⟩ := box h
  cases i <;> cases j <;> cases k <;> cases l
  all_goals simp only [Bool.false_eq_true, Bool.true_eq_false,
    or_false, or_true, iff_true, iff_false, eq_self]
  -- False represents X and true represents O.
  · refine ⟨1.1,1.1,?_⟩  -- XXXX
    norm_num [Flag]
    left
    linarith only [lo,hi,lq,hq]
  · refine ⟨1.1,-1.4,?_⟩  -- XXXO
    norm_num [Flag]
    right
    linarith only [lo,hi,lq,hq]
  · refine ⟨2.2,-1.1,?_⟩  -- XXOX
    norm_num [Flag]
    constructor <;> linarith only [lo,hi,lq,hq]
  · refine ⟨1.1,-1.1,?_⟩  -- XXOO
    norm_num [Flag]
    constructor <;> linarith only [lo,hi,lq,hq]
  · refine ⟨1.1,0.2,?_⟩  -- XOXX
    norm_num [Flag]
    left
    linarith only [lo,hi,lq,hq]
  · exact no_XOXO h
  · refine ⟨1.1,0,?_⟩  -- XOOX
    norm_num [Flag]
    constructor <;> linarith only [lo,hi,lq,hq]
  · refine ⟨1.1,-0.9,?_⟩  -- XOOO
    norm_num [Flag]
    constructor <;> linarith only [lo,hi,lq,hq]
  · refine ⟨0,-1.1,?_⟩  -- OXXX
    norm_num [Flag]
    right
    linarith only [lo,hi,lq,hq]
  · refine ⟨0.2,-1.1,?_⟩  -- OXXO
    norm_num [Flag]
    right
    linarith only [lo,hi,lq,hq]
  · exact no_OXOX h
  · refine ⟨0.7,-1.1,?_⟩  -- OXOO
    norm_num [Flag]
    constructor <;> linarith only [lo,hi,lq,hq]
  · refine ⟨0.5,0.6,?_⟩  -- OOXX
    norm_num [Flag]
    left
    linarith only [lo,hi,lq,hq]
  · refine ⟨0.3,0.6,?_⟩  -- OOXO
    norm_num [Flag]
    left
    linarith only [lo,hi,lq,hq]
  · refine ⟨0.9,0.2,?_⟩  -- OOOX
    norm_num [Flag]
    constructor <;> linarith only [lo,hi,lq,hq]
  · refine ⟨0,0,?_⟩  -- OOOO
    norm_num [Flag]

theorem reversal_four {r : ℝ} (h : Plastic r) (i j k l : Bool) :
    Four r i j k l ↔ Four r l k j i := by
  rw [classify_four h, classify_four h]
  simp only [eq_comm (a := l) (b := k), eq_comm (a := k) (b := j), eq_comm (a := j) (b := i)]
  exact ⟨fun H => H.elim (fun a => .inr (.inr a)) (fun b => b.elim (fun c => .inr (.inl c)) .inl),
    fun H => H.elim (fun a => .inr (.inr a)) (fun b => b.elim (fun c => .inr (.inl c)) .inl)⟩

theorem all_triples {r : ℝ} (h : Plastic r) (i j k : Bool) :
    ∃ x, Mode r x ∧ Flag (x 0) i ∧ Flag (x 1) j ∧ Flag (x 2) k := by
  obtain ⟨x,hx,a,b,c,_⟩ := (four_iff h i j k k).mp
    ((classify_four h i j k k).mpr (.inr (.inr rfl)))
  exact ⟨x,hx,a,b,c⟩

theorem sharp_three {r : ℝ} (h : Plastic r) :
    ∃ x, Mode r x ∧ Flag (x 0) true ∧ Flag (x 1) true ∧
      Flag (x 2) true ∧ Flag (x 3) false :=
  (four_iff h _ _ _ _).mp ((classify_four h _ _ _ _).mpr (.inl rfl))

theorem oriented_five {r : ℝ} (h : Plastic r) :
    (∃ x, Mode r x ∧ 1 < |x 0| ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1 ∧ |x 3| ≤ 1 ∧ |x 4| ≤ 1) ∧
    ¬ (∃ x, Mode r x ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1 ∧ |x 3| ≤ 1 ∧ 1 < |x 4|) := by
  obtain ⟨lo,hi,lq,hq⟩ := box h
  constructor
  · let x := run r 1.1 (-0.9)
    have hx : Mode r x := run_mode _ _ _
    have e : x 0 = 1.1 := by simp [x,run]
    have f : x 1 = -0.9 := by simp [x,run]
    have g : x 3 = 0.2 := by
      change x (0+3) = _
      rw [padovan h hx 0]
      norm_num [e,f]
    refine ⟨x,hx,by norm_num [e],by norm_num [f],?_,by norm_num [g],?_⟩
    · rw [show 2 = 0+2 from rfl,hx 0,e,show 0+1 = 1 from rfl,f]
      apply abs_le.mpr
      constructor <;> linarith
    · rw [show 4 = 0+4 from rfl,four_identity h hx 0,e,show 0+3 = 3 from rfl,g]
      apply abs_le.mpr
      constructor <;> linarith
  · rintro ⟨x,hx,a,_,_,b,c⟩
    have z := contract h hx 0 a b
    change |x 4| ≤ _ at z
    linarith

end PDT.Recovery

namespace PDT.Recovery

/-- The discrete Teager–Kaiser operator on three consecutive signed readings. -/
noncomputable def K (a b c : ℝ) : ℝ := b^2 - a*c

/-- Recover the two coefficients of a real second-order recurrence
    without dividing by a small quantity. The converse requires a nonzero K. -/
theorem identify (p q a b c d : ℝ) (hne : K a b c ≠ 0) :
    (K b c d = q * K a b c ∧ a*d-b*c = p * K a b c) ↔
    (c = -q*a-p*b ∧ d = -q*b-p*c) := by
  unfold K at *
  constructor
  · rintro ⟨eq,ep⟩
    constructor
    · apply (mul_left_cancel₀ hne)
      linear_combination -a * eq - b * ep
    · apply (mul_left_cancel₀ hne)
      linear_combination -b * eq - c * ep
  · rintro ⟨ec,ed⟩
    constructor
    · linear_combination c * ec - b * ed
    · linear_combination a * ed - b * ec

theorem positive {r a b c : ℝ} (h : Plastic r)
    (ec : c = -(r^2-1)*a-r*b) (hn : a ≠ 0 ∨ b ≠ 0) : 0 < K a b c := by
  have g : 0 < 3*r^2-4 := by linarith [(box h).2.2.1]
  have ident : 4*K a b c = (2*b+r*a)^2 + (3*r^2-4)*a^2 := by
    unfold K
    rw [ec]
    ring
  by_cases ha : a = 0
  · have hb := hn.resolve_left (not_not.mpr ha)
    rw [ha] at ident ⊢
    nlinarith [sq_pos_of_ne_zero hb]
  · nlinarith [sq_nonneg (2*b+r*a),mul_pos g (sq_pos_of_ne_zero ha)]

theorem ratio_and_direction {r a b c d : ℝ} (h : Plastic r)
    (ec : c = -(r^2-1)*a-r*b) (ed : d = -(r^2-1)*b-r*c)
    (hn : a ≠ 0 ∨ b ≠ 0) :
    0 < K b c d ∧ K b c d < K a b c ∧ r * K b c d = K a b c ∧
    a*d-b*c = r * K a b c := by
  have hk := positive h ec hn
  obtain ⟨e,f⟩ := (identify r (r^2-1) a b c d hk.ne').mpr ⟨ec,ed⟩
  have hr := h.1
  have hmul : r * K b c d = K a b c := by
    rw [e]
    linear_combination K a b c * h.2
  have hh : 0 < K b c d := by
    by_contra! hn'
    nlinarith
  exact ⟨hh,by nlinarith,hmul,f⟩

theorem cubic_test {r a b c d : ℝ} (h : Plastic r) (hn : K a b c ≠ 0) :
    (r * K b c d = K a b c ∧ a*d-b*c = r*K a b c) ↔
      (c = -(r^2-1)*a-r*b ∧ d = -(r^2-1)*b-r*c) := by
  rw [← identify _ _ _ _ _ _ hn]
  have hr : r ≠ 0 := by linarith [h.1]
  have he : r * ((r^2-1)*K a b c) = K a b c := by
    linear_combination K a b c * h.2
  constructor
  · rintro ⟨g,f⟩
    exact ⟨mul_left_cancel₀ hr (g.trans he.symm), f⟩
  · rintro ⟨g,f⟩
    exact ⟨by rw [g]; exact he,f⟩

theorem reverse_impossible {r a b c d : ℝ} (h : Plastic r)
    (ec : c = -(r^2-1)*a-r*b) (ed : d = -(r^2-1)*b-r*c)
    (hn : a ≠ 0 ∨ b ≠ 0) :
    ¬ (b = -(r^2-1)*d-r*c ∧ a = -(r^2-1)*c-r*b) := by
  obtain ⟨hk,lt,_,_⟩ := ratio_and_direction h ec ed hn
  have rev : K d c b = K b c d := by unfold K; ring
  have rev' : K c b a = K a b c := by unfold K; ring
  intro hf
  have eq := ((identify r (r^2-1) d c b a (by rw [rev]; exact hk.ne')).mpr hf).1
  rw [rev,rev'] at eq
  nlinarith [(box h).2.2.2]

theorem ambiguous_three (r : ℝ) :
    ∃ x, Mode r x ∧ x 0 = 1 ∧ x 1 = -r ∧ x 2 = 1 := by
  refine ⟨run r 1 (-r),run_mode _ _ _,by simp [run],by simp [run],?_⟩
  simp only [run]
  ring

/-- A different oscillator can have exactly the same damping ratio. -/
theorem rate_is_insufficient {r : ℝ} (h : Plastic r) :
    K 0 (-(r^2-1)) 0 = (r^2-1)*K 1 0 (-(r^2-1)) ∧
    0 ≠ -(r^2-1)*(0 : ℝ)-r*(-(r^2-1)) := by
  constructor
  · unfold K; ring
  · nlinarith [h.2,h.1]

end PDT.Recovery
