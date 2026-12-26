module
public import Area.Geometry

@[expose] public section

namespace PDT.PadovanArea
open PDT.Padovan Letter
open PDT.Recovery (Plastic box)

/-- The only terms introduced by incomplete blocks are determined by the counts
    in the parent. A prior c leaves a b, a following c leaves an a. -/
theorem edge_cases {r : ℝ} (h : Plastic r) (w : Word) :
    let k := (r^2-1) * signed r w
    signed r (child false false w) = k + w.count c ∧
    signed r (child true false w) = k + (r^2-1)*w.count b ∧
    signed r (child false true w) = k + r*w.count b - w.count a ∧
    signed r (child true true w) = k + (r+r^2-1)*w.count b - w.count a - w.count c - 1 := by
  obtain ⟨e,f,g⟩ := counts w
  have hr := renewal h w
  unfold signed at *
  dsimp [child,bit]
  simp only [List.append_nil,snoc,area,first,e,f,g,hr]
  simp [e,g]
  exact ⟨by ring, by ring, by ring⟩

theorem interior {w : Word} {i j : Bool} {n : ℕ}
    (hh : parent i j w <:+: S^[n] [a]) : w <:+: S^[n] [a] :=
  (List.infix_append (bit i c) w (bit j c)).trans hh

theorem strict_step {r : ℝ} (h : Plastic r) {n : ℕ} {i j : Bool} {w : Word}
    (hw : parent i j w <:+: S^[n] [a]) (len : 4 ≤ w.length)
    (hp : floorArea r ≤ signed r w)
    (hz : w.count c = 0 → 1 ≤ signed r w) :
    floorArea r < signed r (child i j w) ∧ 0 < (child i j w).count c := by
  have hb := contains_b (interior hw) len
  have hb' : (1:ℝ) ≤ w.count b := by exact_mod_cast hb
  obtain ⟨lo,hi,lq,hq⟩ := box h
  have m : floorArea r < (r^2-1)*signed r w + 0.078 := by
    have h0 := mul_le_mul_of_nonneg_left hp (show 0 ≤ r^2 - 1 by linarith)
    unfold floorArea at h0 ⊢
    nlinarith [sq_nonneg (r^2-1-0.756)]
  obtain ⟨e00,e10,e01,e11⟩ := edge_cases h w
  constructor
  · cases i <;> cases j
    · rw [e00]
      by_cases hc : w.count c = 0
      · rw [hc,Nat.cast_zero]
        unfold floorArea
        nlinarith [mul_le_mul_of_nonneg_left (hz hc) (show 0 ≤ r^2-1 by linarith)]
      · have hc' : (1:ℝ) ≤ w.count c := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hc)
        linarith
    · rw [e01]
      have hi' : (w.count a : ℝ) ≤ w.count b := by
        exact_mod_cast right_cut n w hw
      nlinarith
    · rw [e10]
      nlinarith
    · rw [e11]
      have ht : (w.count a : ℝ) + w.count c + 1 ≤ 2 * w.count b := by
        exact_mod_cast two_cuts n w hw len
      have hmul := mul_le_mul_of_nonneg_left hb' (show 0 ≤ r + r^2 - 3 by linarith)
      linarith
  · have he : (child i j w).count c = w.count b := by
      cases i <;> cases j <;> simp [child,bit,(counts w).2.2]
    rw [he]
    exact hb

theorem lower_induction {r : ℝ} (h : Plastic r) (n : ℕ) (u : Word)
    (hu : u <:+: S^[n] [a]) (len : 4 ≤ u.length) :
    (floorArea r < signed r u ∨ u = leastWord) ∧
    (u.count c = 0 → 1 ≤ signed r u) := by
  induction n generalizing u with
  | zero =>
    have t := hu.length_le
    change u.length ≤ 1 at t
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hu
    obtain ⟨w,i,j,hw,rfl⟩ := factor_cut _ _ hu len
    by_cases long : 4 ≤ w.length
    · obtain ⟨lower,hz⟩ := ih w (interior hw) long
      have hl : floorArea r ≤ signed r w := by
        rcases lower with g|g
        · exact g.le
        · rw [g,(witness h).2]
      obtain ⟨hf,hc⟩ := strict_step h hw long hl hz
      exact ⟨.inl hf,fun he => absurd he (Nat.ne_of_gt hc)⟩
    · have small : w.length ≤ 3 := by omega
      have lp : (parent i j w).length ≤ 5 := by
        cases i <;> cases j <;> simp [parent,bit] <;> omega
      exact short_bound h (short_table _ (factors_complete n _ (interior hw) (by omega))
        small i j (factors_complete n _ hw lp) len)

theorem sharp_floor {r : ℝ} (h : Plastic r) {n : ℕ} {u : Word}
    (hu : u <:+: S^[n] [a]) (len : 4 ≤ u.length) :
    0 < floorArea r ∧ floorArea r ≤ signed r u ∧
    (signed r u = floorArea r ↔ u = leastWord) ∧ signed r u.reverse < 0 := by
  have hp : 0 < floorArea r := by unfold floorArea; linarith [(box h).2.2.1]
  have ht := (lower_induction h n u hu len).1
  have rev : signed r u.reverse = -signed r u := mirror _ _ _ _
  rcases ht with lt|eq
  · exact ⟨hp,lt.le,⟨fun e => (lt.ne e.symm).elim,fun e => by rw [e,(witness h).2]⟩,by linarith⟩
  · rw [eq,(witness h).2] at rev
    rw [eq,(witness h).2]
    exact ⟨hp,le_rfl,iff_of_true rfl rfl,by linarith⟩

theorem sharp_length (r : ℝ) :
    [a,b,a] <:+: S^[8] [a] ∧ signed r [a,b,a] = 0 := by
  constructor
  · exact ⟨[c],[b,b,c],by decide⟩
  · norm_num [signed,area,first,List.count_cons,beq_iff_eq]

end PDT.PadovanArea
