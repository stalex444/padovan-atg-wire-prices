module
public import HigherSpace
public import OneReading

@[expose] public section

namespace PDT.Space
noncomputable section
open ClockSelection Finset
variable {d : ℕ}

abbrev Profile := ℕ → ℕ
def profile (w : Tape) : Profile := fun i => w.count i
def Fits (d : ℕ) (hd : 2 ≤ d) (M : ℕ) (s : Finset Profile) :=
  ∀ ⦃w : Tape⦄, Legal d hd w → w.length ≤ M → profile w ∈ s
def LinearSpace (d : ℕ) (hd : 2 ≤ d) :=
  ∃ B : ℕ, ∀ M : ℕ, ∃ s : Finset Profile, s.card ≤ B*(M+1) ∧ Fits d hd M s

def totalCount (d : ℕ) (p : Profile) := ∑ i ∈ range d, p i

theorem total_eq (hd : 2 ≤ d) {w : Tape} (hw : Legal d hd w) :
    totalCount d (profile w) = w.length := by
  obtain ⟨n,h⟩ := hw
  have hp : ∀ i ∈ w, i < d := fun i hi => alphabet hd n i (h.subset hi)
  clear h
  induction w with
  | nil => simp [totalCount,profile]
  | cons a w ih =>
    have t := ih (fun i hi => hp i (by simp [hi]))
    have ha : a < d := hp a (by simp)
    unfold totalCount profile at *
    simp only [List.count_cons,beq_iff_eq,sum_add_distrib,List.length_cons,t]
    simp [ha]

/-- Distinguishing all counts always requires at least one label per length. -/
theorem length_floor (hd : 2 ≤ d) {s : Finset Profile} {M : ℕ}
    (h : Fits d hd M s) : M+1 ≤ s.card := by
  have t : range (M+1) ⊆ s.image (totalCount d) := by
    intro i hi
    have a := (language hd).sub (full hd 0) (List.take_prefix 0 _).isInfix
    simp only [List.take_zero] at a
    obtain ⟨w,e,p⟩ := (language hd).more a i
    simp only [List.nil_append] at p
    exact mem_image.mpr ⟨_,h p (by have := mem_range.mp hi;omega),(total_eq hd p).trans e⟩
  simpa using (card_le_card t).trans card_image_le

def futureCount (d : ℕ) (hd : 2 ≤ d) (n : ℕ) (p : Profile) :=
  ∑ i ∈ range d, (imageWeight d hd n).val i * p i

theorem future_eq (hd : 2 ≤ d) {w : Tape} (hw : Legal d hd w) (n : ℕ) :
    futureCount d hd n (profile w) = target d hd n w := by
  rw [as_mass hd hw]
  obtain ⟨k,h⟩ := hw
  have hp : ∀ i ∈ w, i < d := fun i hi => alphabet hd k i (h.subset hi)
  clear h
  induction w with
  | nil => simp [futureCount,profile,mass]
  | cons a w ih =>
    have t := ih (fun i hi => hp i (by simp [hi]))
    have ha : a < d := hp a (by simp)
    unfold futureCount profile mass at *
    simp only [List.count_cons,beq_iff_eq,mul_add,sum_add_distrib,t,List.map_cons,List.sum_cons]
    simp [mul_ite,ha,add_comm]

theorem superlinear (hd : 2 ≤ d) (big : 4 ≤ d) (B : ℕ) :
    ∃ m, ∀ M ≥ m, ∀ s : Finset Profile, Fits d hd M s → B*(M+1) < s.card := by
  obtain ⟨m,h⟩ := higher_cost hd big 0 B
  refine ⟨m,fun M hm s g => ?_⟩
  let f (p : Profile) := (totalCount d p,futureCount d hd 0 p)
  have c : Pairs d hd 0 M (s.image f) := by
    intro w p le
    exact mem_image.mpr ⟨profile w,g p le,Prod.ext (total_eq hd p) (future_eq hd p 0)⟩
  exact lt_of_lt_of_le (h M hm _ c) card_image_le

/-- A decoder with K possible side tags. Tag selection can depend on the
    entire seed. The decoder itself may depend on the input limit M. -/
def Tagged (d : ℕ) (hd : 2 ≤ d) (n K M : ℕ) :=
  ∃ f : ℕ × ℕ → Profile, ∀ ⦃w : Tape⦄, Legal d hd w → w.length ≤ M →
    ∃ k < K, f (target d hd n w,k) = profile w

theorem tag_bound (hd : 2 ≤ d) (n K M : ℕ) (t : Tagged d hd n K M) :
    ∃ s : Finset Profile, s.card ≤ (2^(n+1)*K)*(M+1) ∧ Fits d hd M s := by
  classical
  obtain ⟨f,h⟩ := t
  let a := 2^(n+1)
  refine ⟨((range (a*M+1)) ×ˢ range K).image f,?_,?_⟩
  · apply card_image_le.trans
    rw [card_product,card_range,card_range]
    have ap : 0 < a := by unfold a;positivity
    calc
      _ ≤ (a*M+a)*K := by gcongr; omega
      _ = _ := by unfold a;ring
  · intro w p le
    obtain ⟨k,hk,e⟩ := h p le
    have b : target d hd n w ≤ a*M :=
      (target_limit hd p n).trans (Nat.mul_le_mul_left a le)
    exact mem_image.mpr ⟨_,mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le b),
      mem_range.mpr hk⟩,e⟩

theorem no_finite_help (hd : 2 ≤ d) (big : 4 ≤ d) (n K : ℕ) :
    ∃ m, ∀ M ≥ m, ¬ Tagged d hd n K M := by
  obtain ⟨m,h⟩ := superlinear hd big (2^(n+1)*K)
  refine ⟨m,fun M hm t => ?_⟩
  obtain ⟨s,b,c⟩ := tag_bound hd n K M t
  exact (h M hm s c).not_ge b

/-- Only the original length has to be recovered. Tags can depend on the
    whole input and the decoder may change with the length limit. -/
def LengthTags (d : ℕ) (hd : 2 ≤ d) (n K M : ℕ) :=
  ∃ f : ℕ × ℕ → ℕ, ∀ ⦃w : Tape⦄, Legal d hd w → w.length ≤ M →
    ∃ k < K, f (target d hd n w,k) = w.length

theorem original_length_impossible (hd : 2 ≤ d) (big : 4 ≤ d) (n K : ℕ) :
    ∃ m, ∀ M ≥ m, ¬ LengthTags d hd n K M := by
  obtain ⟨m,h⟩ := higher_cost hd big n (2^(n+1)*K)
  refine ⟨m,fun M hm t => ?_⟩
  obtain ⟨f,g⟩ := t
  let a := 2^(n+1)
  let u := range (a*M+1) ×ˢ range K
  let r (x : ℕ × ℕ) := (f x,x.1)
  have hc : Pairs d hd n M (u.image r) := by
    intro w p le
    obtain ⟨k,hk,e⟩ := g p le
    have b : target d hd n w ≤ a*M :=
      (target_limit hd p n).trans (Nat.mul_le_mul_left a le)
    exact mem_image.mpr ⟨(target d hd n w,k),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le b),mem_range.mpr hk⟩,Prod.ext e rfl⟩
  have z := lt_of_lt_of_le (h M hm _ hc) card_image_le
  unfold u at z
  rw [card_product,card_range,card_range] at z
  have ap : 0 < a := by unfold a;positivity
  apply z.not_ge
  calc
    _ ≤ (a*M+a)*K := by gcongr; omega
    _ = _ := by unfold a;ring

open Padovan Padovan.Letter PadovanArea
def index : Letter → ℕ
  | a => 0
  | b => 1
  | c => 2

theorem index_injective : Function.Injective index := by
  intro x y h
  cases x <;> cases y <;> simp_all [index]

theorem same_family (n : ℕ) : family 3 (by decide) n = (W n).map index := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases g : n < 3
    · rw [family,ite_eq_left g]
      interval_cases n <;> rfl
    obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
    rw [split_family,wcubic,List.map_append,ih k (by omega),ih (k+1) (by omega)]

theorem same_image (w : Word) (n : ℕ) :
    nextWord 3 (by decide) n (w.map index) = (S^[n] w).map index := by
  induction w with
  | nil =>
    rw [Function.iterate_fixed S_nil];rfl
  | cons x w ih =>
    change family 3 _ (n+index x) ++ nextWord 3 _ n (w.map index) =
      (S^[n] ([x]++w)).map index
    rw [joined,List.map_append,ih,same_family]
    have e : W (index x) = [x] := by cases x <;> rfl
    rw [show W (n+index x)= S^[n] (W (index x)) from Function.iterate_add_apply _ _ _ _ ,e]

def encoded (s : OrderRecord.State) : Profile
  | 0 => s.1.toNat
  | 1 => s.2.1.toNat
  | 2 => s.2.2.toNat
  | _+3 => 0

theorem same_counts (w : Word) : encoded (OrderRecord.state w) = profile (w.map index) := by
  funext i
  have f (x : Letter) := List.count_map_of_injective w index index_injective x
  unfold profile OrderRecord.state
  by_cases h : i < 3
  · interval_cases i
    · simpa [encoded,index] using (f a).symm
    · simpa [encoded,index] using (f b).symm
    · simpa [encoded,index] using (f c).symm
  obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
  symm
  apply List.count_eq_zero.mpr
  intro hi
  obtain ⟨x,_,e⟩ := List.mem_map.mp hi
  cases x <;> simp [index] at e

def Single (d : ℕ) (hd : 2 ≤ d) :=
  ∃ N, ∀ n ≥ N, ∃ f : ℕ → Profile, ∀ ⦃w : Tape⦄, Legal d hd w →
    f (target d hd n w) = profile w

theorem cubic_single : Single 3 (by decide) := by
  obtain ⟨r,hr⟩ := FamilyBoundaries.family_root_exists (by decide : 2 ≤ 3)
  obtain ⟨N,h⟩ := one_length hr
  refine ⟨N,fun n hn => ⟨fun y => encoded (fromOne r n y),?_⟩⟩
  rintro w ⟨k,g⟩
  rw [same_family,List.infix_map_iff] at g
  obtain ⟨u,p,rfl⟩ := g
  unfold target
  simp only [same_image,List.length_map,h n hn k u p,same_counts]

theorem single_linear (hd : 2 ≤ d) (h : Single d hd) : LinearSpace d hd := by
  obtain ⟨N,n⟩ := h
  obtain ⟨f,e⟩ := n N le_rfl
  refine ⟨2^(N+1)*1,fun M => tag_bound hd N 1 M ?_⟩
  exact ⟨fun p => f p.1,fun _ t _ => ⟨0,by decide,e t⟩⟩

/-- Necessary whole-tile test with no rate or calibration hypothesis. -/
def AreaTest (d : ℕ) :=
  ∃ (L A : ℕ → ℝ) (V : ℕ → Plane) (N : ℕ), Tiles d L A V ∧ Both d L A V N (1/2)

theorem degree (hd : 2 ≤ d) (h : AreaTest d) (l : LinearSpace d hd) : d = 3 := by
  obtain ⟨L,A,V,N,t,g⟩ := h
  by_cases h2 : d = 2
  · subst d
    exact (golden_failure t N (fun n hn => (g n hn).1) (fun n hn => (g n hn).2)).elim
  by_contra e
  obtain ⟨B,hB⟩ := l
  obtain ⟨m,k⟩ := superlinear hd (by omega) B
  obtain ⟨s,b,c⟩ := hB m
  exact (k m le_rfl s c).not_ge b

theorem cubic_test : AreaTest 3 := by
  obtain ⟨r,hr⟩ := FamilyBoundaries.family_root_exists (by decide : 2 ≤ 3)
  obtain ⟨N,h⟩ := cubic_both hr (1/2) (by norm_num)
  exact ⟨_,_,_,_,cubic_tiles hr,h⟩

theorem space_selection (hd : 2 ≤ d) :
    AreaTest d ∧ LinearSpace d hd ↔ d = 3 := by
  constructor
  · exact fun h => degree hd h.1 h.2
  rintro rfl
  exact ⟨cubic_test,single_linear _ cubic_single⟩

theorem observation_selection (hd : 2 ≤ d) :
    AreaTest d ∧ Single d hd ↔ d = 3 := by
  constructor
  · exact fun h => degree hd h.1 (single_linear hd h.2)
  rintro rfl
  exact ⟨cubic_test,cubic_single⟩

end

end PDT.Space
