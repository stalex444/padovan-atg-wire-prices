module
public import ConeSupply

@[expose] public section

namespace PDT.Space
noncomputable section
open Finset
variable {d : ℕ}

/-- A single finite alphabet consists of the entire language through length M. -/
def wordSet (d : ℕ) (hd : 2 ≤ d) (M : ℕ) : Set Tape :=
  {w | Legal d hd w ∧ w.length ≤ M}

theorem words_finite (hd : 2 ≤ d) (M : ℕ) : (wordSet d hd M).Finite := by
  refine ((List.finite_length_le (Fin d) M).image (List.map Fin.val)).subset ?_
  intro w hw
  obtain ⟨⟨k,p⟩,l⟩ := hw
  have all : ∀ i ∈ w, i < d := fun i hi => alphabet hd k i (p.subset hi)
  let v := w.attach.map (fun i => (⟨i.val,all _ i.property⟩ : Fin d))
  refine ⟨v,?_,?_⟩
  · change v.length ≤ M
    simpa [v] using l
  · simp [v,List.map_map,Function.comp_def]

abbrev LegalWords (d : ℕ) (hd : 2 ≤ d) (M : ℕ) := ↥(wordSet d hd M)

instance boundedWords (d : ℕ) (hd : 2 ≤ d) (M : ℕ) :
    Fintype (LegalWords d hd M) := (words_finite hd M).fintype

theorem words_nonempty (hd : 2 ≤ d) (M : ℕ) : Nonempty (LegalWords d hd M) := by
  have p := (language hd).sub (full hd 0) (List.take_prefix 0 _).isInfix
  simp only [List.take_zero] at p
  exact ⟨⟨[],p,Nat.zero_le _⟩⟩

def displayAt (d : ℕ) (hd : 2 ≤ d) (M a : ℕ) (x : LegalWords d hd M) :=
  target d hd a x.val

theorem first_projection (hd : 2 ≤ d) (a n M : ℕ) :
    Determines (displayAt d hd M a) (displayAt d hd M (a+1+n)) ↔
    Set.InjOn Prod.fst (↑(observations d hd a n M) : Set (ℕ × ℕ)) := by
  constructor
  · intro h p hp q hq e
    obtain ⟨x,b,c,rfl⟩ := (observed_iff hd a n M _).mp hp
    obtain ⟨y,u,v,rfl⟩ := (observed_iff hd a n M _).mp hq
    exact Prod.ext e (h ⟨x,b,c⟩ ⟨y,u,v⟩ e)
  · intro h x y e
    have u := all_observed hd a n M x.property.1 x.property.2
    have v := all_observed hd a n M y.property.1 y.property.2
    exact congrArg Prod.snd (h u v e)

theorem second_projection (hd : 2 ≤ d) (a n M : ℕ) :
    Determines (displayAt d hd M (a+1+n)) (displayAt d hd M a) ↔
    Set.InjOn Prod.snd (↑(observations d hd a n M) : Set (ℕ × ℕ)) := by
  constructor
  · intro h p hp q hq e
    obtain ⟨x,b,c,rfl⟩ := (observed_iff hd a n M _).mp hp
    obtain ⟨y,u,v,rfl⟩ := (observed_iff hd a n M _).mp hq
    exact Prod.ext (h ⟨x,b,c⟩ ⟨y,u,v⟩ e) e
  · intro h x y e
    have u := all_observed hd a n M x.property.1 x.property.2
    have v := all_observed hd a n M y.property.1 y.property.2
    exact congrArg Prod.fst (h u v e)

theorem supplied_forward (hd : 2 ≤ d) (a n M : ℕ) (A : TapSystem (LegalWords d hd M)) :
    SuppliedTap A (displayAt d hd M a) (displayAt d hd M (a+1+n)) ↔
    NoExtra (observations d hd a n M) Prod.fst 1 := by
  rw [tap_supply_iff,first_projection,no_extra_iff (by norm_num : (0:ℝ)<1)]

theorem supplied_backward (hd : 2 ≤ d) (a n M : ℕ) (A : TapSystem (LegalWords d hd M)) :
    SuppliedTap A (displayAt d hd M (a+1+n)) (displayAt d hd M a) ↔
    NoExtra (observations d hd a n M) Prod.snd 1 := by
  rw [tap_supply_iff,second_projection,no_extra_iff (by norm_num : (0:ℝ)<1)]

theorem higher_not_supplied (hd : 2 ≤ d) (big : 4 ≤ d) (a n : ℕ) :
    ∃ m, ∀ M ≥ m, ∀ A : TapSystem (LegalWords d hd M),
      (¬ SuppliedTap A (displayAt d hd M a) (displayAt d hd M (a+1+n))) ∧
      (¬ SuppliedTap A (displayAt d hd M (a+1+n)) (displayAt d hd M a)) := by
  obtain ⟨m,h⟩ := higher_both_fail hd big (show (0:ℝ)<1 by norm_num) a n
  refine ⟨m,fun M b A => ?_⟩
  rw [supplied_forward,supplied_backward]
  exact ⟨(h M b).1,(h M b).2.1⟩

theorem cubic_supplies :
    ∃ N, ∀ a ≥ N, ∀ b M : ℕ, ∀ A : TapSystem (LegalWords 3 (by decide) M),
      SuppliedTap A (displayAt 3 (by decide) M a) (displayAt 3 (by decide) M b) := by
  obtain ⟨N,h⟩ := cubic_single
  refine ⟨N,fun a l b M A => supply_from_control A ?_⟩
  obtain ⟨f,u⟩ := h a l
  intro x y e
  have hx := x.property.1
  have hy := y.property.1
  have c := (u hx).symm.trans ((congrArg f e).trans (u hy))
  exact (future_eq _ hx b).symm.trans
    ((congrArg (futureCount 3 (by decide) b) c).trans (future_eq _ hy b))

/-- No prescribed tick, length cutoff, sector scale or contraction rate. -/
theorem direct_selection (hd : 2 ≤ d) (A : ∀ M : ℕ, TapSystem (LegalWords d hd M)) :
    (∃ v, Stable d hd v) ∧
    (∃ a : ℕ, ∀ M : ℕ, SuppliedTap (A M) (displayAt d hd M a)
      (displayAt d hd M (a+1))) ↔ d = 3 := by
  constructor
  · rintro ⟨h,a,t⟩
    have := above_two hd h
    by_contra e
    obtain ⟨m,k⟩ := higher_not_supplied hd (by omega) a 0
    exact (k m le_rfl (A m)).1 (t m)
  intro e
  have g := ((single_minimum hd).mpr e).1
  subst d
  obtain ⟨N,w⟩ := cubic_supplies
  exact ⟨g,N,fun M => w N le_rfl (N+1) M (A M)⟩

end
end PDT.Space
