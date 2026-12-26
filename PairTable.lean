module
public import ErrorPrice

@[expose] public section

namespace PDT.Space
noncomputable section
open Finset
variable {d : ℕ}

abbrev FirstValues (s : Book) := ↥(s.image Prod.fst)
abbrev LastValues (s : Book) := ↥(s.image Prod.snd)

/-- A separate basis vector for each possible display at each endpoint. -/
def relation (s : Book) : Matrix (FirstValues s) (LastValues s) ℂ :=
  Matrix.of fun i j => if (i.val,j.val) ∈ s then 1 else 0

def firstOf (s : Book) (p : ↥s) : FirstValues s :=
  ⟨p.val.1,mem_image_of_mem _ p.property⟩

def lastOf (s : Book) (p : ↥s) : LastValues s :=
  ⟨p.val.2,mem_image_of_mem _ p.property⟩

/-- A tensor restriction from the fully shared diagonal to the observed relation. -/
theorem from_diagonal (s : Book) :
    ∃ (U : Matrix (FirstValues s) ↥s ℂ) (V : Matrix ↥s (LastValues s) ℂ),
      U * (1 : Matrix ↥s ↥s ℂ) * V = relation s := by
  let U : Matrix (FirstValues s) ↥s ℂ := Matrix.of fun i p => if i.val=p.val.1 then 1 else 0
  let V : Matrix ↥s (LastValues s) ℂ := Matrix.of fun p j => if j.val=p.val.2 then 1 else 0
  refine ⟨U,V,?_⟩
  rw [Matrix.mul_one]
  ext i j
  rw [Matrix.mul_apply]
  change _ = if (i.val,j.val) ∈ s then 1 else 0
  have z (p : ↥s) (h : p.val ≠ (i.val,j.val)) : U i p * V p j = 0 := by
    by_cases f : i.val = p.val.1
    · have k : j.val ≠ p.val.2 := fun e => h (Prod.ext f.symm e.symm)
      simp [V,k]
    simp [U,f]
  split
  next h =>
    let p : ↥s := ⟨(i.val,j.val),h⟩
    rw [Finset.sum_eq_single p]
    · simp [p,U,V]
    · exact fun q _ hq => z q (fun e => hq (Subtype.ext e))
    · simp
  next h =>
    exact Finset.sum_eq_zero (fun p _ => z p (by intro e;exact h (e ▸ p.property)))

def Matching (s : Book) : Prop :=
  Set.InjOn Prod.fst (↑s : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (↑s : Set (ℕ × ℕ))

def CanRestore (s : Book) : Prop :=
  ∃ (U : Matrix ↥s (FirstValues s) ℂ) (V : Matrix (LastValues s) ↥s ℂ),
    U * relation s * V = (1 : Matrix ↥s ↥s ℂ)

theorem row_ceiling (s : Book) : (relation s).rank ≤ (s.image Prod.fst).card := by
  simpa using (relation s).rank_le_card_height

theorem col_ceiling (s : Book) : (relation s).rank ≤ (s.image Prod.snd).card := by
  simpa using (relation s).rank_le_card_width

theorem restore_rank (s : Book) (h : CanRestore s) : (relation s).rank = s.card := by
  obtain ⟨U,V,e⟩ := h
  have a := (Matrix.rank_mul_le_left (U * relation s) V).trans (Matrix.rank_mul_le_right U _)
  rw [e,Matrix.rank_one,Fintype.card_coe] at a
  exact le_antisymm ((row_ceiling s).trans card_image_le) a

theorem matching_of_rank (s : Book) (h : (relation s).rank = s.card) : Matching s :=
  ⟨card_image_iff.mp (le_antisymm card_image_le (h ▸ row_ceiling s)),
   card_image_iff.mp (le_antisymm card_image_le (h ▸ col_ceiling s))⟩

theorem matching_restore (s : Book) (h : Matching s) : CanRestore s := by
  let U : Matrix ↥s (FirstValues s) ℂ := Matrix.of fun p i => if firstOf s p=i then 1 else 0
  let V : Matrix (LastValues s) ↥s ℂ := Matrix.of fun j q => if lastOf s q=j then 1 else 0
  refine ⟨U,V,?_⟩
  ext p q
  simp only [Matrix.mul_apply,U,V,Matrix.of_apply,ite_mul,mul_ite,one_mul,mul_one,
    zero_mul,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  change (if (p.val.1,q.val.2) ∈ s then (1:ℂ) else 0) = _
  rw [Matrix.one_apply]
  have eq : (p.val.1,q.val.2) ∈ s ↔ p = q := by
    constructor
    · intro u
      exact Subtype.ext ((h.1 p.property u rfl).trans (h.2 u q.property rfl))
    rintro rfl
    exact p.property
  simp [eq]

theorem restore_iff (s : Book) : CanRestore s ↔ Matching s :=
  ⟨fun h => matching_of_rank s (restore_rank s h),matching_restore s⟩

theorem full_rank_iff (s : Book) : (relation s).rank = s.card ↔ CanRestore s :=
  ⟨fun h => matching_restore s (matching_of_rank s h),restore_rank s⟩

/-- Tick a and tick a+n+1 on the same legal seed. -/
def observations (d : ℕ) (hd : 2 ≤ d) (a n M : ℕ) : Book := by
  classical
  exact ((range (2^(a+1)*M+1)) ×ˢ (range (2^(a+1+n+1)*M+1))).filter
    (fun p => ∃ w : Tape, Legal d hd w ∧ w.length ≤ M ∧
      p = (target d hd a w,target d hd (a+1+n) w))

theorem observed_iff (hd : 2 ≤ d) (a n M : ℕ) (p : ℕ × ℕ) :
    p ∈ observations d hd a n M ↔ ∃ w : Tape, Legal d hd w ∧ w.length ≤ M ∧
      p = (target d hd a w,target d hd (a+1+n) w) := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨w,g,b,rfl⟩ := h
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((target_limit hd g a).trans
    (Nat.mul_le_mul_left _ b))),mem_range.mpr (Nat.lt_succ_of_le
      ((target_limit hd g (a+1+n)).trans (Nat.mul_le_mul_left _ b)))⟩

theorem all_observed (hd : 2 ≤ d) (a n M : ℕ) :
    Later d hd a n M (observations d hd a n M) :=
  fun w g l => (observed_iff hd a n M _).mpr ⟨w,g,l,rfl⟩

theorem first_limit (hd : 2 ≤ d) (a n M : ℕ) :
    ((observations d hd a n M).image Prod.fst).card ≤ 2^(a+1)*M+1 := by
  classical
  apply le_trans _ (card_range _).le
  apply card_le_card
  intro i hi
  obtain ⟨p,g,rfl⟩ := mem_image.mp hi
  exact (mem_product.mp (mem_filter.mp g).1).1

theorem second_limit (hd : 2 ≤ d) (a n M : ℕ) :
    ((observations d hd a n M).image Prod.snd).card ≤ 2^(a+1+n+1)*M+1 := by
  classical
  apply le_trans _ (card_range _).le
  apply card_le_card
  intro i hi
  obtain ⟨p,g,rfl⟩ := mem_image.mp hi
  exact (mem_product.mp (mem_filter.mp g).1).2

end
end PDT.Space
