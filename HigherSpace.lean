module
public import WindowCount
public import ClockSelection

@[expose] public section

namespace PDT.Space
open ClockSelection Filter Topology
noncomputable section
variable {d : ℕ}

/-- The original family, indexed by the number of letters. -/
def Legal (d : ℕ) (hd : 2 ≤ d) (w : Tape) : Prop :=
  ∃ n, w <:+: family d hd n
def sizeAt (d : ℕ) (hd : 2 ≤ d) (n : ℕ) : ℝ := (family d hd n).length

theorem full (hd : 2 ≤ d) (n : ℕ) : Legal d hd (family d hd n) :=
  ⟨n,List.infix_refl _⟩

theorem sizes (hd : 2 ≤ d) : Lengths d (sizeAt d hd) := by
  constructor
  · intro i hi
    unfold sizeAt
    rw [family,ite_eq_left hi];simp
  · intro n
    simp [sizeAt,split_family hd]

theorem nonempty (hd : 2 ≤ d) (n : ℕ) : 0 < (family d hd n).length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases v : n < d
    · rw [family,ite_eq_left v];simp
    obtain ⟨k,rfl⟩ : ∃ k, n=k+d := ⟨n-d,by omega⟩
    rw [split_family hd,List.length_append]
    have := ih k (by omega)
    omega

theorem increment (hd : 2 ≤ d) (n : ℕ) :
    (family d hd (n+1)).length =
      (family d hd n).length + (family d hd n).count (d-1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n+1 < d
    · have e : n ≠ d-1 := by omega
      have a : family d hd n = [n] := by rw [family,ite_eq_left (by omega)]
      rw [family,ite_eq_left h,a]
      simp [e]
    by_cases g : n < d
    · have k : n=d-1 := by omega
      have r : family d hd n = [n] := by rw [family,ite_eq_left g]
      rw [show n+1=0+d by omega,split_family hd,r]
      have a : family d hd 0 = [0] := by rw [family,ite_eq_left (by omega)]
      have b : family d hd (0+1) = [1] := by rw [family,ite_eq_left (by omega)]
      rw [a,b,k];simp
    obtain ⟨k,rfl⟩ : ∃ k, n=k+d := ⟨n-d,by omega⟩
    rw [show k+d+1=k+1+d by omega,split_family hd,split_family hd k,
      List.length_append,List.length_append,List.count_append]
    have a := ih k (by omega)
    have b := ih (k+1) (by omega)
    omega

theorem contains_tiles (hd : 2 ≤ d) (k t : ℕ) :
    ∀ j, k ≤ j → j ≤ k+t → family d hd j <:+: family d hd (k+t*d) := by
  induction t generalizing k with
  | zero =>
    intro j h g
    rw [show j=k by omega];simp
  | succ t ih =>
    intro j h g
    rw [Nat.succ_mul,←Nat.add_assoc,split_family hd]
    by_cases e : j ≤ k+t
    · exact (ih k j h e).trans List.infix_append_left
    rw [show k+t*d+1=k+1+t*d by omega]
    exact (ih (k+1) j (by omega) (by omega)).trans List.infix_append_right

theorem suffix_room (hd : 2 ≤ d) (n k : ℕ) :
    ∃ v : Tape, k ≤ v.length ∧ family d hd (n+k*d) = family d hd n ++ v := by
  induction k with
  | zero => exact ⟨[],by simp,by simp⟩
  | succ k ih =>
    obtain ⟨v,h,e⟩ := ih
    refine ⟨v ++ family d hd (n+k*d+1),?_,?_⟩
    · rw [List.length_append];have := nonempty hd (n+k*d+1);omega
    rw [Nat.succ_mul,←Nat.add_assoc,split_family hd,e,List.append_assoc]

theorem language (hd : 2 ≤ d) : Language (Legal d hd) := by
  constructor
  · rintro w v ⟨n,h⟩ g
    exact ⟨n,g.trans h⟩
  · rintro u v ⟨i,h⟩ ⟨j,g⟩
    have t := contains_tiles hd 0 (i+j)
    exact ⟨_,full hd _,h.trans (t i (by omega) (by omega)),
      g.trans (t j (by omega) (by omega))⟩
  · rintro u ⟨n,p,q,e⟩ k
    obtain ⟨v,hv,dv⟩ := suffix_room hd n k
    let w := q ++ v
    have len : k ≤ w.length := by simp only [w,List.length_append];omega
    refine ⟨w.take k,List.length_take_of_le len,n+k*d,p,w.drop k,?_⟩
    rw [dv,← e]
    simp only [List.append_assoc,List.take_append_drop,w]

theorem alphabet (hd : 2 ≤ d) (n : ℕ) : ∀ i ∈ family d hd n, i < d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n<d
    · rw [family,ite_eq_left h];simpa
    obtain ⟨k,rfl⟩ : ∃ k, n=k+d := ⟨n-d,by omega⟩
    rw [split_family hd]
    intro i mi
    rcases List.mem_append.mp mi with u|u
    · exact ih k (by omega) i u
    exact ih (k+1) (by omega) i u

def target (d : ℕ) (hd : 2 ≤ d) (n : ℕ) (w : Tape) :=
  (nextWord d hd (n+1) w).length

theorem tile_limit (hd : 2 ≤ d) {i : ℕ} (hi : i < d) (n : ℕ) :
    (family d hd (n+i)).length ≤ 2^n := by
  induction n with
  | zero =>
    rw [zero_add,family,ite_eq_left hi];simp
  | succ k ih =>
    rw [show k+1+i=k+i+1 by omega,increment hd,pow_succ]
    have t : (family d hd (k+i)).count (d-1) ≤ (family d hd (k+i)).length :=
      List.count_le_length
    omega

theorem target_limit (hd : 2 ≤ d) {w : Tape} (h : Legal d hd w) (n : ℕ) :
    target d hd n w ≤ 2^(n+1)*w.length := by
  obtain ⟨k,p⟩ := h
  have hp : ∀ i ∈ w, i<d := fun i hi => alphabet hd k i (p.subset hi)
  clear p
  unfold target nextWord
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have t := tile_limit hd (hp i (by simp)) (n+1)
    have u := ih (fun j hj => hp j (by simp [hj]))
    omega


def imageWeight (d : ℕ) (hd : 2 ≤ d) (n : ℕ) : Weight where
  val i := if i < d then (family d hd (n+1+i)).length else 0
  limit := 2^(n+1)
  bounded i := by
    split
    · exact tile_limit hd (by assumption) _
    · exact Nat.zero_le _

theorem as_mass (hd : 2 ≤ d) {w : Tape} (hw : Legal d hd w) (n : ℕ) :
    target d hd n w = mass (imageWeight d hd n) w := by
  obtain ⟨k,p⟩ := hw
  have hp : ∀ i ∈ w, i<d := fun i hi => alphabet hd k i (p.subset hi)
  clear p
  unfold target nextWord mass
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp [imageWeight,hp i hi]

theorem on_tile (hd : 2 ≤ d) (n i : ℕ) :
    nextWord d hd n (family d hd i) = family d hd (i+n) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i < d
    · have e : family d hd i = [i] := by rw [family,ite_eq_left h]
      rw [e];simp [nextWord,Nat.add_comm n i]
    obtain ⟨k,rfl⟩ : ∃ k, i=k+d := ⟨i-d,by omega⟩
    rw [split_family hd,show k+d+n=k+n+d by omega,split_family hd]
    change (family d hd k ++ family d hd (k+1)).flatMap (fun i => family d hd (n+i)) = _
    rw [List.flatMap_append]
    change nextWord d hd n (family d hd k) ++ nextWord d hd n (family d hd (k+1)) = _
    rw [ih k (by omega),ih (k+1) (by omega),show k+1+n=k+n+1 by omega]

/-- An additive prediction with bounded residual would give the same p-th
    power to every expanding root of the length recurrence. -/
theorem lag_mode {L : ℕ → ℝ} (l : Lengths d L) (p : ℕ) (D : ℝ) {z : ℂ}
    (hz : z^d=z+1) (n : ℕ) :
    mode z (fun i => L (i+p)-D*L i) d n =
    z^n * ((z^p - (D:ℂ)) * mode z L d 0) := by
  have h (j : ℕ) : horner z (fun i => L (i+p)-D*L i) n j =
      horner z L (n+p) j - (D:ℂ)*horner z L n j := by
    induction j with
    | zero => simp [horner]
    | succ j ih =>
      simp only [horner,ih, show n+p+j=n+j+p by omega]
      push_cast
      ring
  calc
    _ = mode z L d (n+p) - (D:ℂ)*mode z L d n := by
      unfold mode
      rw [h];push_cast;ring
    _ = _ := by rw [grow l hz (n+p),grow l hz n,pow_add];ring

theorem slope_impossible (hd : 4 ≤ d) {L : ℕ → ℝ} (l : Lengths d L)
    {p : ℕ} (hp : 0 < p) (D K : ℝ) (h : ∀ n, |L (n+p)-D*L n| ≤ K) : False := by
  have small : 2 ≤ d := by omega
  have kill {z : ℂ} (e : z^d=z+1) (b : 1 < ‖z‖) : z^p = (D:ℂ) := by
    have u : ∀ n ≥ 0, |(fun i => L (i+p)-D*L i) n| ≤ K := fun n _ => h n
    obtain ⟨M,hM⟩ := mode_bound u z d
    by_contra bad
    have pos := norm_pos_iff.mpr (mul_ne_zero (sub_ne_zero.mpr bad) (initial small l e))
    obtain ⟨n,hg⟩ := ((tendsto_pow_atTop_atTop_of_one_lt b).eventually
      (eventually_gt_atTop (M / ‖(z^p - (D:ℂ)) * mode z L d 0‖))).exists
    have q := hM n (Nat.zero_le _)
    rw [lag_mode l p D e,norm_mul,norm_pow] at q
    exact (not_lt_of_ge q) ((div_lt_iff₀ pos).mp hg)
  obtain ⟨r,hr1,hr⟩ := FamilyBoundaries.family_root_exists small
  obtain ⟨s,hs0,hs1,hs⟩ := InverseTick.exists_s small
  obtain ⟨u,hu1,hur,hg⟩ := InverseTick.exists_level_outer hr1 hr 1 le_rfl (by omega)
  obtain ⟨hy,_,hn⟩ := InverseTick.level_root small hs0 hs hr (by linarith) hur hg
  have rr : ‖(r:ℂ)‖ = r := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  have a := kill (z := (r:ℂ)) (by exact_mod_cast hr) (by rwa [rr])
  have b := kill hy (by rwa [hn])
  have t := congrArg norm (b.trans a.symm)
  rw [norm_pow,norm_pow,hn,rr] at t
  exact (pow_lt_pow_left₀ hur (by linarith) hp.ne').ne t

theorem unbalanced (hd : 2 ≤ d) (big : 4 ≤ d) (n K : ℕ) :
    ¬ Balanced (Legal d hd) (imageWeight d hd n) K := by
  intro h
  obtain ⟨a,ha⟩ := common_slope (language hd) h (full hd 0) (nonempty hd 0)
  apply slope_impossible big (sizes hd) (Nat.succ_pos n) a K
  intro i
  have t := ha _ (full hd i) (nonempty hd i)
  rw [← as_mass hd (full hd i) n] at t
  unfold target at t
  rw [on_tile] at t
  exact t

def Pairs (d : ℕ) (hd : 2 ≤ d) (n M : ℕ) (s : Book) :=
  ∀ ⦃w : Tape⦄, Legal d hd w → w.length ≤ M → (w.length,target d hd n w) ∈ s

theorem expand_book (hd : 2 ≤ d) {n M : ℕ} {s : Book} (h : Pairs d hd n M s) :
    ∃ t : Book, t.card ≤ s.card*(2^(n+1)+1) ∧
      Covers (Legal d hd) (imageWeight d hd n) M t := by
  let f (p : (ℕ × ℕ) × ℕ) := (p.1.1,p.1.2+p.2)
  refine ⟨(s ×ˢ Finset.range (2^(n+1)+1)).image f,?_,?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_product,Finset.card_range]
  intro w hw le i hi bi
  rw [← as_mass hd hw n] at hi bi
  change i ≤ target d hd n w + 2^(n+1) at bi
  refine Finset.mem_image.mpr ⟨((w.length,target d hd n w),i-target d hd n w),
    Finset.mem_product.mpr ⟨h hw le, Finset.mem_range.mpr (by simp;omega)⟩,?_⟩
  simp [f,hi]

/-- Even just (original length, length after n+1 ticks) requires
    superlinearly many labels for every fixed n. -/
theorem higher_cost (hd : 2 ≤ d) (big : 4 ≤ d) (n B : ℕ) :
    ∃ m, ∀ M ≥ m, ∀ s : Book, Pairs d hd n M s → B*(M+1) < s.card := by
  by_contra! h
  apply unbalanced hd big n (4*(B*(2^(n+1)+1)))
  apply small_balanced (language hd)
  intro m
  obtain ⟨M,g,s,c,hc⟩ := h m
  obtain ⟨t,b,p⟩ := expand_book hd c
  refine ⟨M,g,t,b.trans ?_,p⟩
  calc
    _ ≤ B*(M+1)*(2^(n+1)+1) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

end

end PDT.Space
