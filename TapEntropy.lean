module
public import WordSupply

@[expose] public section

namespace PDT.Space
noncomputable section
open Finset
variable {X : Type} [Fintype X]

theorem log_sum_upper (N : ℕ) :
    ∑ i ∈ range N, (1:ℝ) / ((i:ℝ)+1) ≤ 1 + Real.log N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    by_cases e : n = 0
    · simp [e]
    have h : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero e
    have u := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [Real.log_div h.ne' (by positivity)] at u
    have a : (n:ℝ)/(n+1) + 1/(n+1) = 1 := by field_simp
    linarith only [u,a,ih]

theorem code_sum (h : X → ℕ) (n : ℕ) (small : ∀ x, h x < n) :
    ∑ x, 1 / ((tapCount h x:ℝ)*((h x:ℝ)+1)) ≤ 1 + Real.log n := by
  rw [← sum_fiberwise_of_maps_to (g:=h) (s:=univ) (t:=range n)
    (fun i _ => mem_range.mpr (small i))]
  apply le_trans _ (log_sum_upper n)
  apply sum_le_sum
  intro i _
  let s := univ.filter (fun x => h x = i)
  have se : ∀ x ∈ s, 1 / ((tapCount h x:ℝ)*((h x:ℝ)+1)) =
      1 / ((s.card:ℝ)*((i:ℝ)+1)) := by
    intro x hx
    have a := (mem_filter.mp hx).2
    unfold tapCount s
    rw [a]
  rw [sum_congr rfl se,sum_const,nsmul_eq_mul]
  change (s.card:ℝ) * (1 / ((s.card:ℝ)*((i:ℝ)+1))) ≤ _
  by_cases e : s.card=0
  · rw [e,Nat.cast_zero,zero_mul]
    positivity
  have u : (0:ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero e
  exact le_of_eq (by field_simp)

/-- Entropy of a zero-based index h bounded by n, via the harmonic comparison law. -/
theorem index_entropy [Nonempty X] (h : X → ℕ) (n : ℕ) (small : ∀ x, h x < n) :
    tapEntropy h ≤ (∑ x, Real.log ((h x:ℝ)+1)) / Fintype.card X +
      Real.log (1+Real.log n) := by
  let N := (Fintype.card X:ℝ)
  let B := 1+Real.log n
  have np : 0 < N := by unfold N;exact_mod_cast (Fintype.card_pos (α:=X))
  have bp : 0 < B := by unfold B; linarith [Real.log_natCast_nonneg n]
  let w (x : X) := 1 / ((tapCount h x:ℝ)*((h x:ℝ)+1))
  have t (x : X) : Real.log N - Real.log (tapCount h x) - Real.log ((h x:ℝ)+1)
      - Real.log B ≤ N/B * w x - 1 := by
    have p : 0 < (tapCount h x:ℝ) := by exact_mod_cast tap_count_pos h x
    have a := Real.log_le_sub_one_of_pos (show 0 < N/B * w x by unfold w;positivity)
    rw [Real.log_mul (by positivity) (by unfold w;positivity),
      Real.log_div np.ne' bp.ne',show Real.log (w x)= - (Real.log (tapCount h x)
        + Real.log ((h x:ℝ)+1)) by
          unfold w
          rw [Real.log_div one_ne_zero (by positivity),Real.log_one,zero_sub,
            Real.log_mul p.ne' (by positivity)]] at a
    linarith only [a]
  have all := sum_le_sum (s:=univ) (fun x _ => t x)
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,mul_one] at all
  have le : N/B * (∑ x, w x) ≤ N :=
    (mul_le_mul_of_nonneg_left (code_sum h n small) (by positivity : 0 ≤ N/B)).trans
      (le_of_eq (div_mul_cancel₀ N bp.ne'))
  change Real.log N - (∑ x, Real.log (tapCount h x))/N ≤
    (∑ x, Real.log ((h x:ℝ)+1))/N + Real.log B
  apply le_of_mul_le_mul_left _ np
  rw [mul_sub,mul_add,mul_div_cancel₀ _ np.ne',mul_div_cancel₀ _ np.ne']
  unfold N B at *
  linarith only [all,le]

theorem class_code (f : X → ℕ) :
    ∃ h : X → ℕ, Function.Injective (Together f h) ∧ ∀ x, h x < tapCount f x := by
  let rank (j : ℕ) := Fintype.equivFin {x : X // f x = j}
  let h (x : X) := (rank (f x) ⟨x,rfl⟩).val
  refine ⟨h,?_,fun x => ?_⟩
  · intro x y e
    obtain ⟨a,b⟩ := (paired_equal f h x y).mp e
    have eq (j : ℕ) (z : X) (p : f z = j) : h z = (rank j ⟨z,p⟩).val := by
      subst j;rfl
    rw [eq (f y) x a,eq (f y) y rfl] at b
    exact congrArg Subtype.val ((rank _).injective (Fin.ext b))
  · have e := (rank (f x) ⟨x,rfl⟩).isLt
    change h x < Fintype.card {y // f y = f x} at e
    rwa [Fintype.card_subtype] at e

def blockRead (f : X → ℕ) (n : ℕ) (w : Fin n → X) : ℕ :=
  @Encodable.encode _ (Encodable.ofCountable (Fin n → ℕ)) (fun i => f (w i))

omit [Fintype X] in
theorem block_equality (f : X → ℕ) (n : ℕ) (v w : Fin n → X) :
    blockRead f n v = blockRead f n w ↔ ∀ i, f (v i) = f (w i) := by
  let : Encodable (Fin n → ℕ) := Encodable.ofCountable _
  change Encodable.encode (fun i => f (v i)) = Encodable.encode (fun i => f (w i)) ↔ _
  exact ⟨fun h => congrFun (Encodable.encode_injective h),fun h => congrArg _ (funext h)⟩

theorem block_count (f : X → ℕ) (n : ℕ) (w : Fin n → X) :
    tapCount (blockRead f n) w = ∏ i, tapCount f (w i) := by
  let e : {v // blockRead f n v = blockRead f n w} ≃
      ((i : Fin n) → {y // f y = f (w i)}) :=
    (Equiv.subtypeEquivRight (fun v => block_equality f n v w)).trans
      (Equiv.subtypePiEquivPi (α:=Fin n) (β:=fun _ => X) (p:=fun i y => f y = f (w i)))
  have h := Fintype.card_congr e
  rw [Fintype.card_pi,Fintype.card_subtype] at h
  simpa only [Fintype.card_subtype,tapCount] using h

theorem coord_mean [Nonempty X] (a : X → ℝ) {n : ℕ} (i : Fin n) :
    (∑ w : Fin n → X, a (w i)) / Fintype.card (Fin n → X) =
    (∑ x, a x) / Fintype.card X := by
  let Y := {j : Fin n // j ≠ i} → X
  let e : (Fin n → X) ≃ X × Y := Equiv.piSplitAt i (fun _ => X)
  have p : 0 < (Fintype.card Y:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=Y))
  have t := Fintype.sum_equiv e (fun w => a (w i)) (fun q => a q.1) (fun w => rfl)
  rw [t,Fintype.card_congr e,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  have u : 0 < (Fintype.card X:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=X))
  field_simp

theorem mean_block_log [Nonempty X] (f : X → ℕ) (n : ℕ) :
    (∑ w, Real.log (tapCount (blockRead f n) w)) / Fintype.card (Fin n → X) =
    (n:ℝ) * ((∑ x, Real.log (tapCount f x)) / Fintype.card X) := by
  have z (w : Fin n → X) : Real.log (tapCount (blockRead f n) w) =
      ∑ i, Real.log (tapCount f (w i)) := by
    rw [block_count,Nat.cast_prod,Real.log_prod]
    exact fun i _ => ne_of_gt (by exact_mod_cast tap_count_pos f (w i))
  simp_rw [z]
  rw [sum_comm,Finset.sum_div]
  simp_rw [coord_mean (fun x => Real.log (tapCount f x))]
  simp

/-- The block comparison from independent products, the full-label formula and
    the cone tap bound applied to the supplementary index. -/
def BlockBound (A : TapSystem X) : Prop :=
  ∀ (f : X → ℕ) (n : ℕ) (h : (Fin n → X) → ℕ),
    Function.Injective (Together (blockRead f n) h) →
    (n:ℝ)*Real.log (Fintype.card X) ≤ (n:ℝ)*A.base f + tapEntropy h

theorem finite_entropy_bound [Nonempty X] (A : TapSystem X) (b : BlockBound A)
    (f : X → ℕ) (n : ℕ) :
    (n:ℝ)*(tapEntropy f - A.base f) ≤ Real.log (1+(n:ℝ)*Real.log (Fintype.card X)) := by
  obtain ⟨h,k,u⟩ := class_code (blockRead f n)
  have p (w : Fin n → X) : h w < Fintype.card (Fin n → X) :=
    (u w).trans_le (card_le_univ _)
  have m := index_entropy h _ p
  have r : (∑ w, Real.log ((h w:ℝ)+1)) / Fintype.card (Fin n → X) ≤
      (∑ w, Real.log (tapCount (blockRead f n) w)) / Fintype.card (Fin n → X) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    exact fun w _ => Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_of_lt (u w))
  rw [mean_block_log] at r
  have e : Real.log (Fintype.card (Fin n → X)) = (n:ℝ)*Real.log (Fintype.card X) := by
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow]
  rw [e] at m
  unfold tapEntropy
  linarith only [b f n h k,m,r]

theorem remove_log_slack {u c : ℝ} (p : 0 ≤ c)
    (h : ∀ n : ℕ, (n:ℝ)*u ≤ Real.log (1+(n:ℝ)*c)) : u ≤ 0 := by
  by_contra! q
  obtain ⟨k,v⟩ := exists_nat_gt (4*(1+c)/u^2)
  let n := k+1
  have d : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by unfold n;omega)
  have np : 0 < (n:ℝ) := by linarith
  have g : 4*(1+c) < (n:ℝ)*u^2 := (div_lt_iff₀ (sq_pos_of_pos q)).mp
    (v.trans (show (k:ℝ) < (n:ℝ) by exact_mod_cast (show k < n from Nat.lt_succ_self k)))
  let z := 1+(n:ℝ)*c
  have zp : 0 < z := by unfold z;positivity
  have b := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr zp)
  rw [Real.log_sqrt zp.le] at b
  have le : (n:ℝ)*u ≤ 2*Real.sqrt z := by
    have hz : (n:ℝ)*u ≤ Real.log z := h n
    linarith only [b,hz]
  have a := pow_le_pow_left₀ (by positivity) le 2
  rw [mul_pow,mul_pow,Real.sq_sqrt zp.le] at a
  unfold z at a
  linarith only [a,d,mul_lt_mul_of_pos_left g np]

theorem exact_tap_price [Nonempty X] (A : TapSystem X) (b : BlockBound A) (f : X → ℕ) :
    A.base f = tapEntropy f := by
  exact le_antisymm (A.upper f) (sub_nonpos.mp (remove_log_slack
    (Real.log_natCast_nonneg _) (finite_entropy_bound A b f)))

def conditionalNats (g f : X → ℕ) : ℝ := tapEntropy (Together f g) - tapEntropy f

theorem exact_increment [Nonempty X] (A : TapSystem X) (b : BlockBound A) (f g : X → ℕ) :
    A.base (Together f g) - A.base f = conditionalNats g f := by
  rw [exact_tap_price A b,exact_tap_price A b];rfl

theorem conditional_sum (g f : X → ℕ) :
    conditionalNats g f =
      (∑ x, (Real.log (tapCount f x) - Real.log (tapCount (Together f g) x))) / Fintype.card X := by
  unfold conditionalNats tapEntropy
  rw [sum_sub_distrib,sub_div];ring

/-- The two extra properties needed for the exact value:
    additivity for separate copies, and a tap bound after the first attachment. -/
def CopyRules (A : TapSystem X) : Prop :=
  ∀ n : ℕ, ∃ B : TapSystem (Fin n → X),
    (∀ f : X → ℕ, B.base (blockRead f n) = (n:ℝ)*A.base f) ∧
    (∀ u h, B.base (Together u h) ≤ B.base u + tapEntropy h)

theorem block_comparison (A : TapSystem X) (rules : CopyRules A) : BlockBound A := by
  intro f n h inj
  obtain ⟨B,a,t⟩ := rules n
  have e := t (blockRead f n) h
  rw [B.full _ inj,a,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow] at e
  exact e

theorem positive_conditional [Nonempty X] {f g : X → ℕ} {x y : X}
    (u : f x = f y) (v : g x ≠ g y) : 0 < conditionalNats g f := by
  rw [conditional_sum]
  apply div_pos _ (by exact_mod_cast (Fintype.card_pos (α:=X)))
  have e (i : X) : univ.filter (fun j => Together f g j = Together f g i) ⊆
      univ.filter (fun j => f j = f i) := by
    intro j b
    exact mem_filter.mpr ⟨mem_univ _,((paired_equal f g _ _).mp (mem_filter.mp b).2).1⟩
  have s : tapCount (Together f g) x < tapCount f x := by
    apply card_lt_card
    refine ⟨e x,?_⟩
    intro a
    have b := a (show y ∈ univ.filter (fun j => f j = f x) from
      mem_filter.mpr ⟨mem_univ _,u.symm⟩)
    exact v ((paired_equal f g _ _).mp (mem_filter.mp b).2).2.symm
  apply sum_pos'
  · intro i _
    exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast tap_count_pos _ i)
      (by exact_mod_cast (show tapCount (Together f g) i ≤ tapCount f i from card_le_card (e i))))
  · exact ⟨x,mem_univ _,sub_pos.mpr (Real.log_lt_log
      (by exact_mod_cast tap_count_pos _ x) (by exact_mod_cast s))⟩

theorem zero_iff_supplied [Nonempty X] (A : TapSystem X) (rules : CopyRules A) (f g : X → ℕ) :
    A.base (Together f g) - A.base f = 0 ↔ SuppliedTap A f g := by
  constructor
  · intro k
    rw [exact_increment A (block_comparison A rules)] at k
    apply supply_from_control
    intro x y e
    by_contra v
    exact (positive_conditional e v).ne' k
  · intro h
    exact sub_eq_zero.mpr (h A.base A.source)

theorem language_increment {d : ℕ} (hd : 2 ≤ d) (a b M : ℕ)
    (A : TapSystem (LegalWords d hd M)) (r : CopyRules A) :
    let f := displayAt d hd M a
    let g := displayAt d hd M b
    A.base (Together f g) - A.base f = conditionalNats g f ∧
    (conditionalNats g f = 0 ↔ SuppliedTap A f g) := by
  let := words_nonempty hd M
  have t := exact_increment A (block_comparison A r) (displayAt d hd M a) (displayAt d hd M b)
  exact ⟨t,t ▸ zero_iff_supplied A r (displayAt d hd M a) (displayAt d hd M b)⟩

theorem entropy_selection {d : ℕ} (hd : 2 ≤ d) :
    (∃ v, Stable d hd v) ∧ (∃ a : ℕ, ∀ M : ℕ,
      conditionalNats (displayAt d hd M (a+1)) (displayAt d hd M a) = 0) ↔ d = 3 := by
  have e (a M : ℕ) :
      conditionalNats (displayAt d hd M (a+1)) (displayAt d hd M a) = 0 ↔
      SuppliedTap (entropySystem _) (displayAt d hd M a) (displayAt d hd M (a+1)) := by
    let := words_nonempty hd M
    constructor
    · intro h
      apply supply_from_control
      intro x y u
      by_contra v
      exact (positive_conditional u v).ne' h
    · intro h
      exact sub_eq_zero.mpr (h _ (entropySystem _).source)
  simp_rw [e]
  exact direct_selection hd (fun M => entropySystem _)

end
end PDT.Space
