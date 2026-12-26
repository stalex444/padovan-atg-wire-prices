module
public import Area.Minimum

@[expose] public section

namespace PDT.PadovanArea
open PDT.Padovan Letter
open PDT.Recovery (Plastic K box)

def updates (r x y z t : ℝ) : Prop :=
  z = -(r^2-1)*x - r*y ∧ t = -(r^2-1)*y - r*z

noncomputable def det (U V : ℝ × ℝ) := U.1*V.2 - U.2*V.1
noncomputable def observed (x y z t : ℝ) :=
  area (det (y,x) (z,y)) (det (z,y) (t,z)) (det (t,z) (y,x))

theorem weights (x y z t : ℝ) : observed x y z t = area (K x y z) (K y z t) (x*t-y*z) := by
  unfold observed det K
  dsimp
  ring_nf

theorem factorization {r x y z t : ℝ} (h : Plastic r)
    (hx : updates r x y z t) (hn : x ≠ 0 ∨ y ≠ 0) (w : Word) :
    observed x y z t w = K x y z * signed r w := by
  have hk := PDT.Recovery.positive h hx.1 hn
  obtain ⟨hu,hv⟩ := (PDT.Recovery.identify r (r^2-1) x y z t hk.ne').mpr hx
  rw [weights,hu,hv]
  unfold signed
  rw [← scale,mul_one,mul_comm (r^2-1),mul_comm r]

/-- A single measurement of chirality, using the adjacent pairs of
    four signed readings as step vectors in the given order. -/
theorem joint {r x y z t : ℝ} (h : Plastic r) (hx : updates r x y z t)
    (hn : x ≠ 0 ∨ y ≠ 0) {n : ℕ} {w : Word}
    (hw : w <:+: S^[n] [a]) (hl : 4 ≤ w.length) :
    0 < K y z t ∧ K y z t < K x y z ∧ r * K y z t = K x y z ∧
    0 < K x y z * floorArea r ∧ K x y z * floorArea r ≤ observed x y z t w ∧
    (observed x y z t w = K x y z * floorArea r ↔ w = leastWord) ∧
    observed x y z t w.reverse = -observed x y z t w ∧ observed x y z t w.reverse < 0 := by
  obtain ⟨hp,lt,rr,_⟩ := PDT.Recovery.ratio_and_direction h hx.1 hx.2 hn
  have h0 := lt_trans hp lt
  obtain ⟨m,bnd,eq,rev⟩ := sharp_floor h hw hl
  rw [factorization h hx hn w, factorization h hx hn w.reverse]
  have he : signed r w.reverse = -signed r w := mirror _ _ _ _
  exact ⟨hp,lt,rr,mul_pos h0 m,mul_le_mul_of_nonneg_left bnd h0.le,
    ⟨fun h' => eq.mp (mul_left_cancel₀ h0.ne' h'),fun h' => by rw [eq.mpr h']⟩,
    by rw [he,mul_neg],mul_neg_of_pos_of_neg h0 rev⟩

theorem four_sharp {r x y z t : ℝ} (h : Plastic r) (hx : updates r x y z t)
    (hn : x ≠ 0 ∨ y ≠ 0) :
    (∀ (n : ℕ) (w : Word), w <:+: S^[n] [a] → w.length = 4 → K y z t ≤ observed x y z t w)
    ∧ ([b,b,c,b] <:+: S^[9] [a] ∧ observed x y z t [b,b,c,b] = K y z t) := by
  constructor
  · intro n w hw hl
    have hk := PDT.Recovery.positive h hx.1 hn
    have hq := ((PDT.Recovery.identify r (r^2-1) x y z t hk.ne').mpr hx).1
    rw [factorization h hx hn, hq, mul_comm (r^2-1)]
    exact mul_le_mul_of_nonneg_left (four_margin h hw hl) hk.le
  · refine ⟨⟨[a],[c,c,a,b],by decide⟩,?_⟩
    rw [weights]
    norm_num [area,first,List.count_cons,beq_iff_eq]

/-- Across a substitution, the outside of each block acts by contraction.
    The internal ab in each image of c restores one K₀ of signed area. -/
theorem measured_renewal {r x y z t : ℝ} (h : Plastic r) (hx : updates r x y z t)
    (hn : x ≠ 0 ∨ y ≠ 0) (w : Word) :
    observed x y z t (S w) = (r^2-1) * observed x y z t w + K x y z * w.count c := by
  rw [factorization h hx hn, factorization h hx hn, renewal h w]
  ring

def shifted (r a b c d : ℝ) : Prop :=
  ∃ k, updates r (a-k) (b-k) (c-k) (d-k)

def shiftedFive (r a b c d e : ℝ) : Prop :=
  ∃ k, updates r (a-k) (b-k) (c-k) (d-k) ∧ e-k = -(r^2-1)*(c-k) - r*(d-k)

theorem remove_offset {r : ℝ} (h : Plastic r) (a b c d : ℝ) :
    shifted r a b c d ↔ d-c = -(r^2-1)*(b-a) - r*(c-b) := by
  constructor
  · rintro ⟨k,h1,h2⟩
    linarith only [h1,h2]
  · intro h1
    have hp : 1 + (r^2-1) + r ≠ 0 := by linarith [h.1,(box h).2.2.1]
    let k := (c + (r^2-1)*a + r*b) / (1 + (r^2-1) + r)
    have hk : k * (1 + (r^2-1) + r) = c + (r^2-1)*a + r*b := div_mul_cancel₀ _ hp
    exact ⟨k,by linarith only [hk],by linarith only [hk,h1]⟩

theorem baseline {r a b c d k : ℝ} (h : Plastic r)
    (f : updates r (a-k) (b-k) (c-k) (d-k)) : k = a+b-d := by
  obtain ⟨e,g⟩ := f
  rw [e] at g
  linear_combination g + (a-k)*h.2

theorem shifted_both_ways {r a b c d : ℝ} (h : Plastic r) (hf : shifted r a b c d) :
    shifted r d c b a ↔ d-c = b-a := by
  rw [remove_offset h] at hf ⊢
  constructor
  · intro g
    apply mul_left_cancel₀ (show 1-(r^2-1) ≠ 0 by linarith [(box h).2.2.2])
    linarith only [hf,g]
  · intro g
    rw [g] at hf
    rw [show c-d = -(b-a) by linarith]
    linarith only [hf]

theorem shifted_example {r : ℝ} (h : Plastic r) :
    shifted r 0 1 (1-r) (2-r) ∧ shifted r (2-r) (1-r) 1 0 := by
  rw [remove_offset h,remove_offset h]
  constructor <;> ring

theorem differences {r a b c d e : ℝ} (h : Plastic r) :
    shiftedFive r a b c d e ↔ updates r (b-a) (c-b) (d-c) (e-d) := by
  constructor
  · rintro ⟨k,⟨h1,h2⟩,h3⟩
    constructor <;> linarith only [h1,h2,h3]
  · rintro ⟨f,g⟩
    obtain ⟨k,hk⟩ := (remove_offset h a b c d).mpr f
    exact ⟨k,hk,by linarith only [hk.2,g]⟩

theorem five_orient {r a b c d e : ℝ} (h : Plastic r) (f : shiftedFive r a b c d e)
    (hn : b-a ≠ 0 ∨ c-b ≠ 0) : ¬ shiftedFive r e d c b a := by
  have h0 := (differences h).mp f
  intro g
  have h1 := (differences h).mp g
  exact PDT.Recovery.reverse_impossible h h0.1 h0.2 hn
    ⟨by linarith only [h1.1],by linarith only [h1.2]⟩

end PDT.PadovanArea
