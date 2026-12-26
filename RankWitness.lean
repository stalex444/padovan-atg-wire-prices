module
public import PairTable

@[expose] public section

namespace PDT.Space
noncomputable section
open Finset
variable {d : ℕ}

/-- A one-letter extension produces a strictly later target and a controlled first target. -/
theorem extend_observation (hd : 2 ≤ d) (a n M : ℕ) {p : ℕ × ℕ}
    (h : p ∈ observations d hd a n M) (u : p.1 < M) :
    ∃ q ∈ observations d hd a n M, q.1 ≤ p.1 + 2^(a+1) ∧ p.2 < q.2 := by
  obtain ⟨w,g,_,rfl⟩ := (observed_iff hd a n M p).mp h
  change target d hd a w < M at u
  obtain ⟨v,e,b⟩ := (language hd).more g 1
  have l : (w++v).length ≤ M := by
    rw [List.length_append]
    have := tgt_min hd a w
    omega
  have k := target_limit hd ((language hd).sub b List.infix_append_right) a
  rw [e,Nat.mul_one] at k
  have j := tgt_min hd (a+1+n) v
  refine ⟨_,all_observed hd a n M b l,?_⟩
  simp only [tgt_add]
  omega

theorem empty_observed (hd : 2 ≤ d) (a n M : ℕ) : (0,0) ∈ observations d hd a n M := by
  have q := (language hd).sub (full hd 0) (List.take_prefix 0 _).isInfix
  simp only [List.take_zero] at q
  exact all_observed hd a n M q (Nat.zero_le _)

/-- For every first-coordinate cutoff choose a point with largest second coordinate. -/
theorem frontier_points (hd : 2 ≤ d) (a n M : ℕ) :
    ∃ f : ℕ → ↥(observations d hd a n M), ∀ k : ℕ,
      (f k).val.1 ≤ k ∧ ∀ p ∈ observations d hd a n M, p.1 ≤ k → p.2 ≤ (f k).val.2 := by
  let s := observations d hd a n M
  have h (k : ℕ) : ∃ f : ↥s, f.val.1 ≤ k ∧ ∀ p ∈ s, p.1 ≤ k → p.2 ≤ f.val.2 := by
    obtain ⟨q,b,u⟩ := exists_max_image (s.filter (fun p => p.1 ≤ k)) Prod.snd
      ⟨(0,0),mem_filter.mpr ⟨empty_observed hd a n M,Nat.zero_le _⟩⟩
    exact ⟨⟨q,(mem_filter.mp b).1⟩,(mem_filter.mp b).2,fun p t l => u p (mem_filter.mpr ⟨t,l⟩)⟩
  exact Classical.axiomOfChoice h

theorem triangular_minor (hd : 2 ≤ d) (a n M : ℕ) :
    ∃ f : Fin (M / 2^(a+1) + 1) → ↥(observations d hd a n M),
     ∀ i j, i < j → ((f i).val.1,(f j).val.2) ∉ observations d hd a n M := by
  obtain ⟨b,h⟩ := frontier_points hd a n M
  let B := 2^(a+1)
  let f : Fin (M / B + 1) → ↥(observations d hd a n M) := fun i => b (B*i.val)
  refine ⟨f,fun i j ij e => ?_⟩
  have hi : i.val+1 ≤ j.val := ij
  have g := Nat.mul_le_mul_left B hi
  rw [Nat.mul_succ] at g
  have kp : 0 < B := by unfold B;positivity
  have l : B*j.val ≤ M := (Nat.mul_le_mul_left B (Nat.le_of_lt_succ j.isLt)).trans (Nat.mul_div_le _ _)
  have p : (f i).val.1 ≤ B*i.val := (h _).1
  obtain ⟨q,r,x,y⟩ := extend_observation hd a n M (f i).property (by omega)
  change q.1 ≤ (f i).val.1 + B at x
  have le : q.2 ≤ (f j).val.2 := (h _).2 q r (by omega)
  have bad : (f j).val.2 ≤ (f i).val.2 := (h (B*i.val)).2 ((f i).val.1,(f j).val.2) e p
  exact (y.trans_le (le.trans bad)).false

theorem minor_rank (s : Book) {k : ℕ} (f : Fin k → ↥s)
    (h : ∀ i j, i < j → ((f i).val.1,(f j).val.2) ∉ s) :
    k ≤ (relation s).rank := by
  let U := (relation s).submatrix (firstOf s ∘ f) (lastOf s ∘ f)
  have tri : U.BlockTriangular OrderDual.toDual := by
    intro i j e
    change (if ((f i).val.1,(f j).val.2) ∈ s then (1:ℂ) else 0) = 0
    exact ite_eq_right (h i j e)
  have det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U tri]
    apply prod_eq_one
    intro i _
    change (if ((f i).val.1,(f i).val.2) ∈ s then (1:ℂ) else 0) = 1
    exact ite_eq_left (f i).property
  have r := U.rank_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det];exact isUnit_one))
  rw [Fintype.card_fin] at r
  exact r.ge.trans ((relation s).rank_submatrix_le _ _)

theorem rank_sandwich (hd : 2 ≤ d) (a n M : ℕ) :
    M / 2^(a+1) + 1 ≤ (relation (observations d hd a n M)).rank ∧
    (relation (observations d hd a n M)).rank ≤ 2^(a+1)*M+1 := by
  obtain ⟨f,h⟩ := triangular_minor hd a n M
  exact ⟨minor_rank _ f h,(row_ceiling _).trans (first_limit hd a n M)⟩

theorem share_product {D : ℝ} {a b : ℕ} (u : 0 < a) (v : 0 < b) :
    share D (a*b) = share D a + share D b := by
  unfold share
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_mul]

/-- Tick a reports exponent a+1. The cost difference is at most a+1 bits per unit distance. -/
theorem relation_price (hd : 2 ≤ d) {D : ℝ} (hD : 0 < D) (a n M : ℕ) :
    |share D (relation (observations d hd a n M)).rank - share D (M+1)| ≤ (↑a+1)*D := by
  let B := 2^(a+1)
  have b : 0 < B := by unfold B;positivity
  have e : share D B = (↑a+1)*D := by
    unfold share B
    push_cast
    rw [Real.log_pow]
    push_cast
    have z := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    field_simp
  obtain ⟨l,r⟩ := rank_sandwich hd a n M
  let R := (relation (observations d hd a n M)).rank
  change M / B + 1 ≤ R at l
  change R ≤ B*M+1 at r
  have pos : 0 < R := (Nat.succ_pos _).trans_le l
  have low : M+1 ≤ B*R := by
    have tmp := Nat.mul_le_mul_left B l
    rw [Nat.mul_succ] at tmp
    have := Nat.div_add_mod M B
    have := Nat.mod_lt M b
    omega
  have up : R ≤ B*(M+1) := by rw [Nat.mul_succ];omega
  have x := mono_share hD (Nat.succ_pos _) low
  have y := mono_share hD pos up
  rw [share_product b pos,e] at x
  rw [share_product b (Nat.succ_pos _),e] at y
  change |share D R - share D (M+1)| ≤ _
  exact abs_sub_le_iff.mpr ⟨by linarith only [y],by linarith only [x]⟩

end
end PDT.Space
