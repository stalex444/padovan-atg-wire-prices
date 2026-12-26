module
public import Mathlib

@[expose] public section

/- Counting distinct pairs (length, sum of bounded letter weights). -/
namespace PDT.Space
open Finset
abbrev Tape := List ℕ
abbrev Book := Finset (ℕ × ℕ)
variable {P : Tape → Prop} {B M : ℕ}
structure Weight where
  val : ℕ → ℕ
  limit : ℕ
  bounded : ∀ i, val i ≤ limit

variable {j : Weight}
def mass (j : Weight) (w : Tape) := (w.map j.val).sum
theorem mass_add (j : Weight) (u v : Tape) :
    mass j (u++v) = mass j u + mass j v := by simp [mass]

/-- Every factor is allowed. Any two allowed words occur in some common word,
    and every allowed word has arbitrarily long right continuations. -/
structure Language (P : Tape → Prop) : Prop where
  sub : ∀ ⦃w v⦄, P w → v <:+: w → P v
  both : ∀ ⦃u v⦄, P u → P v → ∃ w, P w ∧ u <:+: w ∧ v <:+: w
  more : ∀ ⦃u⦄, P u → ∀ k, ∃ w : Tape, w.length = k ∧ P (u ++ w)

def slot (w : Tape) (n i : ℕ) := (w.drop i).take n
theorem slot_spec {u w : Tape} (h : u <:+: w) :
    ∃ i, i+u.length ≤ w.length ∧ slot w u.length i = u := by
  obtain ⟨p,q,rfl⟩ := h
  refine ⟨p.length,by simp,?_⟩
  simp [slot,List.append_assoc]

theorem jump (w : Tape) (j : Weight) (n i : ℕ) :
    mass j (slot w n (i+1)) ≤ mass j (slot w n i) + j.limit ∧
    mass j (slot w n i) ≤ mass j (slot w n (i+1)) + j.limit := by
  have a (k : ℕ) : mass j (w.take (k+n)) =
      mass j (w.take k) + mass j (slot w n k) := by
    rw [List.take_add,mass_add];rfl
  have b (k : ℕ) : mass j (w.take (k+1)) ≤ mass j (w.take k)+j.limit ∧
      mass j (w.take k) ≤ mass j (w.take (k+1)) := by
    rw [List.take_add_one,mass_add]
    have l : mass j (w[k]?.toList) ≤ j.limit := by
      cases w[k]? <;> simp [mass,j.bounded]
    omega
  have x := a (i+1)
  rw [show i+1+n = i+n+1 by omega] at x
  have y := a i
  have z := b i
  have t := b (i+n)
  omega

theorem via_zero (f : ℕ → ℕ) {J : ℕ}
    (step : ∀ i, f (i+1) ≤ f i + J ∧ f i ≤ f (i+1)+J)
    (i k : ℕ) (h : (f 0 ≤ k ∧ k ≤ f i) ∨ (f i ≤ k ∧ k ≤ f 0)) :
    ∃ p ≤ i, f p ≤ k ∧ k ≤ f p + J := by
  induction i with
  | zero => exact ⟨0, le_rfl, by omega⟩
  | succ i ih =>
    by_cases e : f (i+1) ≤ k ∧ k ≤ f (i+1)+J
    · exact ⟨i+1,le_rfl,e⟩
    by_cases g : f i ≤ k ∧ k ≤ f i + J
    · exact ⟨i,by omega,g⟩
    obtain ⟨p,hp,ep⟩ := ih (by have := step i; omega)
    exact ⟨p,by omega,ep⟩

theorem fill (l : Language P) {u v : Tape} (a : P u) (b : P v)
    (len : u.length = v.length) (lo : mass j u ≤ B) (hi : B ≤ mass j v) :
    ∃ w, P w ∧ w.length = u.length ∧ mass j w ≤ B ∧ B ≤ mass j w + j.limit := by
  obtain ⟨w,h,hu,hv⟩ := l.both a b
  obtain ⟨i,li,ei⟩ := slot_spec hu
  obtain ⟨k,lk,ek⟩ := slot_spec hv
  rw [←len] at lk ek
  let f (m : ℕ) := mass j (slot w u.length m)
  have x : f i ≤ B := by unfold f;rw [ei];exact lo
  have y : B ≤ f k := by unfold f;rw [ek];exact hi
  have t : ∃ p, p + u.length ≤ w.length ∧ f p ≤ B ∧ B ≤ f p + j.limit := by
    by_cases g : f 0 ≤ B
    · obtain ⟨p,hp,ep⟩ := via_zero f (jump w j u.length) k B (.inl ⟨g,y⟩)
      exact ⟨p,by omega,ep⟩
    obtain ⟨p,hp,ep⟩ := via_zero f (jump w j u.length) i B (.inr ⟨x,by omega⟩)
    exact ⟨p,by omega,ep⟩
  obtain ⟨p,hp,ep⟩ := t
  exact ⟨slot w u.length p,l.sub h ((List.take_prefix _ _).isInfix.trans
    (List.drop_suffix _ _).isInfix),List.length_take_of_le (by rw [List.length_drop];omega),ep⟩

def Covers (P : Tape → Prop) (j : Weight) (M : ℕ) (s : Book) :=
  ∀ ⦃u : Tape⦄, P u → u.length ≤ M → ∀ t, mass j u ≤ t → t ≤ mass j u+j.limit → (u.length,t) ∈ s
def width (s : Book) (i : ℕ) := (s.filter (fun p => p.1=i)).card

theorem span_le (l : Language P) {s : Book} (c : Covers P j M s)
    {u v : Tape} (a : P u) (b : P v) (len : u.length = v.length) (m : u.length ≤ M) :
    mass j v ≤ mass j u + width s u.length := by
  have g : (Icc (mass j u) (mass j v)).card ≤ width s u.length := by
    apply card_le_card_of_injOn (fun t => (u.length,t))
    · intro t ht
      obtain ⟨lo,hi⟩ := mem_Icc.mp ht
      obtain ⟨w,p,e,f⟩ := fill l a b len lo hi
      have hw := c p (by omega) t f.1 f.2
      rw [e] at hw
      exact mem_filter.mpr ⟨hw,rfl⟩
    · intro a _ b _ e
      exact congrArg Prod.snd e
  rw [Nat.card_Icc] at g
  omega

theorem sum_width (s : Book) (n : ℕ) : ∑ k ∈ range n, width s k ≤ s.card := by
  unfold width
  rw [sum_card_fiberwise_eq_card_filter s _ Prod.fst]
  exact card_filter_le _ _

/-- A discrepancy at one length forces many different records across lengths. -/
theorem spread (l : Language P) {s : Book} (c : Covers P j M s)
    {u v : Tape} (a : P u) (b : P v) (e : u.length = v.length)
    (m : u.length ≤ M) :
    (M-u.length+1) * (mass j v - mass j u) ≤ 2*s.card := by
  let n := M-u.length+1
  have h (k : ℕ) (hk : k ∈ range n) :
      mass j v - mass j u ≤ width s (u.length+k) + width s k := by
    have z := mem_range.mp hk
    dsimp [n] at z
    obtain ⟨p,hp,x⟩ := l.more a k
    obtain ⟨q,hq,y⟩ := l.more b k
    have h1 := span_le l c x y (by simp [hp,hq,e]) (by rw [List.length_append,hp];omega)
    have h2 := span_le l c (l.sub y List.infix_append_right)
      (l.sub x List.infix_append_right) (by omega) (by omega)
    rw [mass_add,mass_add,List.length_append,hp] at h1
    rw [hq] at h2
    omega
  have o := sum_width s (u.length+n)
  rw [sum_range_add] at o
  have t := sum_le_sum h
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at t
  change n * _ ≤ _
  have q := sum_width s n
  omega

def OftenSmall (P : Tape → Prop) (j : Weight) (B : ℕ) :=
  ∀ m, ∃ M ≥ m, ∃ s : Book, s.card ≤ B*(M+1) ∧ Covers P j M s

def Balanced (P : Tape → Prop) (j : Weight) (K : ℕ) :=
  ∀ ⦃u v : Tape⦄, P u → P v → u.length = v.length → mass j v ≤ mass j u + K

theorem small_balanced (l : Language P) (c : OftenSmall P j B) : Balanced P j (4*B) := by
  intro u v a b e
  obtain ⟨M,m,s,h,g⟩ := c (2*u.length)
  have q := spread l g a b e (by omega)
  have k : (M-u.length+1)*(mass j v-mass j u) ≤ (M-u.length+1)*(4*B) := by
    apply q.trans
    calc
      _ ≤ 2*(B*(M+1)) := by omega
      _ = (M+1)*(2*B) := by ring
      _ ≤ (2*(M-u.length+1))*(2*B) := by gcongr;omega
      _ = _ := by ring
  have r := Nat.le_of_mul_le_mul_left k (by omega)
  omega

/-- Compare an arbitrary long word with equal-size pieces. -/
theorem portions (l : Language P) (h : Balanced P j B)
    {u : Tape} (hu : P u) (k : ℕ) {w : Tape} (hw : P w) (e : w.length = k*u.length) :
    k*mass j u ≤ mass j w + k*B ∧ mass j w ≤ k*mass j u + k*B := by
  induction k generalizing w with
  | zero =>
    rw [Nat.zero_mul,List.length_eq_zero_iff] at e
    simp [e,mass]
  | succ k ih =>
    rw [Nat.succ_mul] at e
    have t := l.sub hw (List.take_prefix u.length w).isInfix
    have v := l.sub hw (List.drop_suffix u.length w).isInfix
    have ulen : (w.take u.length).length = u.length := List.length_take_of_le (by omega)
    have b := h t hu ulen
    have c := h hu t ulen.symm
    have m := ih v (by rw [List.length_drop];omega)
    have q := congrArg (mass j) (List.take_append_drop u.length w)
    rw [mass_add] at q
    rw [Nat.succ_mul,Nat.succ_mul]
    omega

theorem compare_words (l : Language P) (h : Balanced P j B)
    {u v : Tape} (a : P u) (b : P v) :
    v.length * mass j u ≤ u.length * mass j v + u.length*B + v.length*B := by
  have nil := l.sub a (List.take_prefix 0 u).isInfix
  simp only [List.take_zero] at nil
  obtain ⟨w,hw,p⟩ := l.more nil (v.length * u.length)
  simp only [List.nil_append] at p
  have t := portions l h a v.length p hw
  have z := portions l h b u.length p (hw.trans (Nat.mul_comm _ _))
  omega

theorem common_slope (l : Language P) (h : Balanced P j B) {u₀ : Tape}
    (hp : P u₀) (pp : 0 < u₀.length) :
    ∃ t : ℝ, ∀ w : Tape, P w → 0 < w.length →
        |(mass j w : ℝ) - t*w.length| ≤ B := by
  let A := {z : ℝ | ∃ w : Tape, P w ∧ 0 < w.length ∧
    z = ((mass j w : ℝ) - B) / w.length}
  have ne : A.Nonempty := ⟨_,u₀,hp,pp,rfl⟩
  have ub {v : Tape} (hv : P v) (pv : 0 < v.length) :
      ∀ z ∈ A, z ≤ ((mass j v : ℝ) + B) / v.length := by
    rintro z ⟨u,hu,pu,rfl⟩
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have e : (v.length : ℝ) * mass j u ≤
        (u.length : ℝ) * mass j v + u.length*(B : ℝ) + v.length*(B : ℝ) := by
      exact_mod_cast compare_words l h hu hv
    linarith only [e]
  have bd : BddAbove A := ⟨_,ub hp pp⟩
  refine ⟨sSup A,fun w hw pw => ?_⟩
  have x : ((mass j w : ℝ) - B) / w.length ≤ sSup A :=
    le_csSup bd ⟨w,hw,pw,rfl⟩
  have y := csSup_le ne (ub hw pw)
  have t : 0 < (w.length : ℝ) := by positivity
  rw [abs_le]
  constructor <;> linarith only [(div_le_iff₀ t).mp x,(le_div_iff₀ t).mp y]

end PDT.Space
