module
public import PriceGap

@[expose] public section

namespace PDT.Space
noncomputable section
open ClockSelection
variable {d : ℕ} {D : ℝ}

/-- Price of a common diagonal label at half-perimeter D. Only nonempty catalogues are used. -/
def share (D : ℝ) (N : ℕ) := Real.log (N:ℝ) * (D / Real.log 2)

def NearFloor {α : Type} (T : ℕ → Finset α → Prop) (D : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ M ≥ m, ∃ s, T M s ∧
    share D s.card ≤ (1+ε)*share D (M+1)

theorem log_window {X Y r u A B : ℝ} {k : ℕ} (x : 0<X) (a : 0<A) (b : 0<B)
    (hr : 1<r) (hu : 1<u) (h : X ≤ A*r^k) (q : X*u^k ≤ B*Y) :
    (1+Real.log u/Real.log r)*Real.log X ≤
    Real.log Y + (Real.log B + (Real.log u/Real.log r)*Real.log A) := by
  have rp : 0 < r := by linarith
  have up : 0 < u := by linarith
  have y : 0<Y := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) q) b.le
  have h₁ := Real.log_le_log x h
  rw [Real.log_mul a.ne' (by positivity),Real.log_pow] at h₁
  have h₂ := Real.log_le_log (by positivity) q
  rw [Real.log_mul x.ne' (by positivity),Real.log_pow,Real.log_mul b.ne' y.ne'] at h₂
  have lr := Real.log_pos hr
  have t := mul_le_mul_of_nonneg_left h₁ (div_pos (Real.log_pos hu) lr).le
  have e : Real.log u / Real.log r * ((k:ℝ)*Real.log r) = (k:ℝ)*Real.log u := by
    field_simp
  linarith only [t,e,h₂]

theorem pair_log_bound (hd : 2 ≤ d) (big : 4 ≤ d) {r : ℝ} (hr : 1 < r)
    (he : r^d = r+1) {z : ℂ} (hz : z^d=z+1) (hi : 1 < ‖z‖) (lo : ‖z‖ < r) (n : ℕ) :
    ∃ C : ℝ, ∀ M : ℕ, 5 ≤ M → ∀ s : Book, Pairs d hd n M s →
      (1+Real.log ‖z‖/Real.log r)*Real.log (↑(M+1:ℕ):ℝ) ≤ Real.log s.card + C := by
  obtain ⟨B,b,h⟩ := finite_power_gap hd hr he hz hi lo n
  have rr := FamilyBoundaries.family_descent big hr he
  have rp : 0 < r := by linarith
  refine ⟨Real.log B + (Real.log ‖z‖ / Real.log r)*Real.log (4*r^(d+1)),fun M m s g => ?_⟩
  obtain ⟨k,q,f⟩ := h M (by rw [he];linarith [show (5:ℝ) ≤ M by exact_mod_cast m]) s g
  push_cast
  exact log_window (by positivity) (by positivity) b hr hi q f

def Gap {α : Type} (T : ℕ → Finset α → Prop) (D : ℝ) :=
  ∃ η C : ℝ, 1/4 < η ∧ ∀ M : ℕ, 5 ≤ M → ∀ s, T M s →
      (1+η)*share D (M+1) ≤ share D s.card + C

theorem pair_rates (hd : 2 ≤ d) (big : 4 ≤ d) (hD : 0 < D) (n : ℕ) :
    Gap (Pairs d hd n) D := by
  obtain ⟨r,hr,he⟩ := FamilyBoundaries.family_root_exists hd
  obtain ⟨z,hz,hi,lo,h4⟩ := outer_separation big hr he
  obtain ⟨C,c⟩ := pair_log_bound hd big hr he hz hi lo n
  refine ⟨Real.log ‖z‖/Real.log r,C*(D/Real.log 2),?_,fun M m s g => ?_⟩
  · have a := Real.log_lt_log (by linarith : 0 < r) h4
    rw [Real.log_pow] at a
    apply (lt_div_iff₀ (Real.log_pos hr)).mpr
    push_cast at a
    linarith
  · unfold share
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (c M m s g) (div_pos hD (Real.log_pos (by norm_num))).le

theorem project_pairs (hd : 2 ≤ d) (n : ℕ) {s : Finset Profile} {M : ℕ}
    (g : Fits d hd M s) : ∃ t : Book, Pairs d hd n M t ∧ t.card ≤ s.card := by
  refine ⟨s.image (fun p => (totalCount d p,futureCount d hd n p)),?_,Finset.card_image_le⟩
  intro w p le
  exact Finset.mem_image.mpr ⟨profile w,g p le,Prod.ext (total_eq hd p) (future_eq hd p n)⟩

theorem pair_floor (hd : 2 ≤ d) {n M : ℕ} {s : Book} (h : Pairs d hd n M s) :
    M+1 ≤ s.card := by
  have t : Finset.range (M+1) ⊆ s.image Prod.fst := by
    intro i hi
    have a := (language hd).sub (full hd 0) (List.take_prefix 0 _).isInfix
    simp only [List.take_zero] at a
    obtain ⟨w,e,p⟩ := (language hd).more a i
    simp only [List.nil_append] at p
    exact Finset.mem_image.mpr ⟨_,h p (by have := Finset.mem_range.mp hi;omega),e⟩
  simpa using (Finset.card_le_card t).trans Finset.card_image_le

theorem mono_share (hD : 0 < D) {a b : ℕ} (ha : 0 < a) (e : a ≤ b) :
    share D a ≤ share D b :=
  mul_le_mul_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast e))
    (div_pos hD (Real.log_pos (by norm_num))).le

theorem profile_rates (hd : 2 ≤ d) (big : 4 ≤ d) (hD : 0 < D) :
    Gap (Fits d hd) D := by
  obtain ⟨η,C,a,h⟩ := pair_rates hd big hD 0
  refine ⟨η,C,a,fun M m s g => ?_⟩
  obtain ⟨t,e,q⟩ := project_pairs hd 0 g
  exact (h M m t e).trans (add_le_add (mono_share hD ((Nat.succ_pos _).trans_le
    (pair_floor hd e)) q) le_rfl)


theorem price_large (hD : 0 < D) (R : ℝ) :
    ∃ m : ℕ, ∀ M ≥ m, R < share D (M+1) := by
  have hp := div_pos hD (Real.log_pos (show (1:ℝ) < 2 by norm_num))
  obtain ⟨m,e⟩ := exists_nat_gt (Real.exp (R/(D/Real.log 2)))
  refine ⟨m,fun M h => ?_⟩
  have t := Real.log_lt_log (Real.exp_pos _) (lt_trans e
    (show (m:ℝ) < ↑(M+1:ℕ) by exact_mod_cast Nat.lt_succ_of_le h))
  rw [Real.log_exp] at t
  exact (div_lt_iff₀ hp).mp t

theorem linear_near {α : Type} {T : ℕ → Finset α → Prop}
    (hD : 0 < D) (u : ∃ B : ℕ, ∀ M : ℕ, ∃ s, T M s ∧ 0 < s.card ∧ s.card ≤ B*(M+1)) :
    NearFloor T D := by
  obtain ⟨B,b⟩ := u
  obtain ⟨s,_,a,c⟩ := b 0
  have hb : 0 < B := by simpa using a.trans_le c
  intro ε hε
  obtain ⟨m,h⟩ := price_large hD (share D B / ε)
  refine ⟨m,fun M hm => ?_⟩
  obtain ⟨t,f,p,q⟩ := b M
  refine ⟨t,f,(mono_share hD p q).trans ?_⟩
  have e : share D (B*(M+1)) = share D B + share D (M+1) := by
    unfold share
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_mul]
  linarith only [e,(div_lt_iff₀ hε).mp (h M hm)]

theorem gap_excludes {α : Type} {T : ℕ → Finset α → Prop}
    (hD : 0 < D) (g : Gap T D) : ¬ NearFloor T D := by
  obtain ⟨η,C,a,h⟩ := g
  intro l
  obtain ⟨m,w⟩ := l (1/4) (by norm_num)
  obtain ⟨k,e⟩ := price_large hD (C/(η-1/4))
  let M := k+m+5
  obtain ⟨s,b,t⟩ := w M (by unfold M;omega)
  have v := (div_lt_iff₀ (sub_pos.mpr a)).mp (e M (by unfold M;omega))
  linarith only [h M (by unfold M;omega) s b,t,v]

theorem above_two (hd : 2 ≤ d) (g : ∃ v, Stable d hd v) : 3 ≤ d := by
  obtain ⟨v,h⟩ := g
  obtain ⟨L,A,V,N,t,f⟩ := necessary_area hd h
  by_contra! hn
  have : d = 2 := by omega
  subst d
  exact golden_failure t N (fun n h => (f n h).1) (fun n h => (f n h).2)

theorem price_selection (hd : 2 ≤ d) (hD : 0 < D) :
    (∃ v, Stable d hd v) ∧ NearFloor (Fits d hd) D ↔ d = 3 := by
  constructor
  · rintro ⟨h,f⟩
    have := above_two hd h
    by_contra e
    exact gap_excludes hD (profile_rates hd (by omega) hD) f
  intro e
  obtain ⟨h,B,b⟩ := (record_minimum hd).mpr e
  refine ⟨h,linear_near hD ⟨B,fun M => ?_⟩⟩
  obtain ⟨s,c,f⟩ := b M
  exact ⟨s,f,(Nat.succ_pos _).trans_le (length_floor hd f),c⟩

theorem joint_selection (hd : 2 ≤ d) (hD : 0 < D) (n : ℕ) :
    (∃ v, Stable d hd v) ∧ NearFloor (Pairs d hd n) D ↔ d = 3 := by
  constructor
  · rintro ⟨h,f⟩
    have := above_two hd h
    by_contra e
    exact gap_excludes hD (pair_rates hd (by omega) hD n) f
  intro e
  obtain ⟨h,B,b⟩ := (record_minimum hd).mpr e
  refine ⟨h,linear_near hD ⟨B,fun M => ?_⟩⟩
  obtain ⟨s,c,f⟩ := b M
  obtain ⟨t,g,q⟩ := project_pairs hd n f
  exact ⟨t,g,(Nat.succ_pos _).trans_le (pair_floor hd g),q.trans c⟩

theorem bounded_iff_leading (hd : 2 ≤ d) (hD : 0 < D) (h : ∃ v, Stable d hd v) (n : ℕ) :
    LinearSpace d hd ↔ NearFloor (Pairs d hd n) D := by
  exact ⟨fun f => ((joint_selection hd hD n).mpr ((record_minimum hd).mp ⟨h,f⟩)).2,
    fun f => ((record_minimum hd).mpr ((joint_selection hd hD n).mp ⟨h,f⟩)).2⟩

def Display (d : ℕ) (hd : 2 ≤ d) (n M : ℕ) (s : Finset ℕ) :=
  ∀ ⦃w : Tape⦄, Legal d hd w → w.length ≤ M → target d hd n w ∈ s

theorem display_near (hd : 2 ≤ d) (hD : 0 < D) (n : ℕ) :
    NearFloor (Display d hd n) D := by
  refine linear_near hD ⟨2^(n+1),fun M => ⟨Finset.range (2^(n+1)*M+1),?_,?_,?_⟩⟩
  · intro w hw m
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((target_limit hd hw n).trans (Nat.mul_le_mul_left _ m)))
  · simp
  · rw [Finset.card_range,Nat.mul_succ]
    have : 0 < (2:ℕ)^(n+1) := by positivity
    omega

end
end PDT.Space
