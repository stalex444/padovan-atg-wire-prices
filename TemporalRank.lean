module
public import RankWitness

@[expose] public section
namespace PDT.Space
noncomputable section
open Finset
variable {d : ℕ} {D : ℝ}

/-- A finite test of retaining the extra reading in the presence of arbitrary
    finite side labels. The allowed histories can be restricted or repeated
    under different tags. This is a shared-index test, not a cone probe. -/
def NoExtra (s : Book) (f : ℕ × ℕ → ℕ) (D : ℝ) : Prop :=
  ∀ c : Finset ((ℕ × ℕ) × ℕ), (∀ p ∈ c, p.1 ∈ s) →
    share D (c.image (fun p => (f p.1,p.2))).card = share D c.card

theorem equal_share_count (hD : 0 < D) {a b : ℕ} (u : 0 < a) (v : 0 < b)
    (e : share D a = share D b) : a = b := by
  have h := div_pos hD (Real.log_pos (show (1:ℝ) < 2 by norm_num))
  have t : Real.log (a:ℝ) = Real.log (b:ℝ) := mul_right_cancel₀ h.ne' e
  exact_mod_cast Real.log_injOn_pos (show (a:ℝ) ∈ Set.Ioi 0 from by rw [Set.mem_Ioi];exact_mod_cast u)
    (show (b:ℝ) ∈ Set.Ioi 0 from by rw [Set.mem_Ioi];exact_mod_cast v) t

theorem no_extra_iff (hD : 0 < D) (s : Book) (f : ℕ × ℕ → ℕ) :
    NoExtra s f D ↔ Set.InjOn f (↑s : Set (ℕ × ℕ)) := by
  constructor
  · intro h p hp q hq e
    let c : Finset ((ℕ × ℕ) × ℕ) := {(p,0),(q,0)}
    let g (x : (ℕ × ℕ) × ℕ) := (f x.1,x.2)
    have l : (p,0) ∈ c := by simp [c]
    have r : (q,0) ∈ c := by simp [c]
    have v : c.Nonempty := ⟨_,l⟩
    have k := h c (by
      intro b hb
      simp only [c,mem_insert,mem_singleton] at hb
      rcases hb with rfl|rfl
      · exact hp
      · exact hq)
    have eq : (c.image g).card = c.card :=
      equal_share_count hD (card_pos.mpr (image_nonempty.mpr v)) (card_pos.mpr v) k
    exact congrArg Prod.fst ((card_image_iff.mp eq) l r (Prod.ext e rfl))
  · intro h c e
    apply congrArg (share D)
    apply card_image_iff.mpr
    intro p hp q hq eq
    have a := congrArg Prod.fst eq
    have b := congrArg Prod.snd eq
    exact Prod.ext (h (e p hp) (e q hq) a) b

theorem free_both_iff_restore (hD : 0 < D) (s : Book) :
    NoExtra s Prod.fst D ∧ NoExtra s Prod.snd D ↔ CanRestore s := by
  rw [no_extra_iff hD,no_extra_iff hD,restore_iff];rfl

theorem late_matching (hd : 2 ≤ d) (h : Single d hd) :
    ∃ N, ∀ a ≥ N, ∀ n M : ℕ, Matching (observations d hd a n M) := by
  obtain ⟨N,f⟩ := h
  refine ⟨N,fun a l n M => ?_⟩
  obtain ⟨u,hu⟩ := f a l
  obtain ⟨v,hv⟩ := f (a+1+n) (by omega)
  constructor
  · intro p hp q hq e
    obtain ⟨x,hx,_,rfl⟩ := (observed_iff hd a n M p).mp hp
    obtain ⟨y,hy,_,rfl⟩ := (observed_iff hd a n M q).mp hq
    have c := (hu hx).symm.trans ((congrArg u e).trans (hu hy))
    exact Prod.ext e ((future_eq hd hx _).symm.trans
      ((congrArg (futureCount d hd (a+1+n)) c).trans (future_eq hd hy _)))
  · intro p hp q hq e
    obtain ⟨x,hx,_,rfl⟩ := (observed_iff hd a n M p).mp hp
    obtain ⟨y,hy,_,rfl⟩ := (observed_iff hd a n M q).mp hq
    have c := (hv hx).symm.trans ((congrArg v e).trans (hv hy))
    exact Prod.ext ((future_eq hd hx _).symm.trans
      ((congrArg (futureCount d hd a) c).trans (future_eq hd hy _))) e

/-- Even the more informative of the two displays incurs unbounded
    additional common-label cost in every higher degree. -/
theorem extra_cost (hd : 2 ≤ d) (big : 4 ≤ d) (hD : 0 < D) (a n : ℕ) :
    ∃ η C : ℝ, 1/4 < η ∧ ∀ M : ℕ, 5 ≤ M →
      let s := observations d hd a n M
      η*share D (M+1) ≤ share D s.card - share D
        (max (s.image Prod.fst).card (s.image Prod.snd).card) + C := by
  obtain ⟨η,C,p,h⟩ := later_rates hd big hD a n
  let B := 2^(a+1+n+1)
  have b : 0 < B := by unfold B;positivity
  refine ⟨η,C+share D B,p,fun M m => ?_⟩
  let s := observations d hd a n M
  let J := max (s.image Prod.fst).card (s.image Prod.snd).card
  have u : J ≤ B*(M+1) := by
    rw [Nat.mul_succ]
    have r : 2^(a+1) ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
    exact max_le ((first_limit hd a n M).trans (Nat.add_le_add
      (Nat.mul_le_mul_right _ r) b)) ((second_limit hd a n M).trans (Nat.add_le_add_left b _))
  have pos : 0 < J := lt_of_lt_of_le (card_pos.mpr (image_nonempty.mpr
    (show s.Nonempty from ⟨_,empty_observed hd a n M⟩))) (le_max_left _ _)
  have k := mono_share hD pos u
  rw [share_product b (Nat.succ_pos _)] at k
  have e := h M m _ (all_observed hd a n M)
  change η*share D (M+1) ≤ share D s.card - share D J + (C+share D B)
  change (1+η)*share D (M+1) ≤ share D s.card + C at e
  linarith only [e,k]

theorem higher_both_fail (hd : 2 ≤ d) (big : 4 ≤ d) (hD : 0 < D) (a n : ℕ) :
    ∃ m : ℕ, ∀ M ≥ m,
      let s := observations d hd a n M
      (¬ NoExtra s Prod.fst D) ∧ (¬ NoExtra s Prod.snd D) ∧ ¬ CanRestore s := by
  obtain ⟨η,C,p,h⟩ := extra_cost hd big hD a n
  obtain ⟨m,b⟩ := price_large hD (C/η)
  refine ⟨m+5,fun M l => ?_⟩
  let s := observations d hd a n M
  have k := (div_lt_iff₀ (show 0<η by linarith)).mp (b M (by omega))
  have e := h M (by omega)
  have q : max (s.image Prod.fst).card (s.image Prod.snd).card ≠ s.card := by
    intro g
    change η*share D (M+1) ≤ share D s.card - share D
      (max (s.image Prod.fst).card (s.image Prod.snd).card) + C at e
    rw [g] at e
    linarith only [e,k]
  have u : ¬ NoExtra s Prod.fst D := fun c => q
    (max_eq_left (card_image_le.trans (card_image_iff.mpr ((no_extra_iff hD _ _).mp c)).ge)
      |>.trans (card_image_iff.mpr ((no_extra_iff hD _ _).mp c)))
  have v : ¬ NoExtra s Prod.snd D := fun c => q
    (max_eq_right (card_image_le.trans (card_image_iff.mpr ((no_extra_iff hD _ _).mp c)).ge)
      |>.trans (card_image_iff.mpr ((no_extra_iff hD _ _).mp c)))
  exact ⟨u,v,fun c => u ((free_both_iff_restore hD _).mpr c).1⟩

theorem reversible_selection (hd : 2 ≤ d) :
    (∃ v, Stable d hd v) ∧
    (∃ N, ∀ a ≥ N, ∀ n M : ℕ, CanRestore (observations d hd a n M)) ↔ d = 3 := by
  constructor
  · rintro ⟨h,N,k⟩
    have := above_two hd h
    by_contra e
    obtain ⟨m,q⟩ := higher_both_fail hd (by omega) (show (0:ℝ)<1 by norm_num) N 0
    exact (q m le_rfl).2.2 (k N le_rfl 0 m)
  intro e
  obtain ⟨u,v⟩ := (single_minimum hd).mpr e
  obtain ⟨N,k⟩ := late_matching hd v
  exact ⟨u,N,fun a b n M => matching_restore _ (k a b n M)⟩

theorem price_preserved (hD : 0 < D) (hd : 2 ≤ d) (a n M : ℕ) :
    let s := observations d hd a n M
    share D (relation s).rank = share D s.card ↔ CanRestore s := by
  let s := observations d hd a n M
  have p : 0 < (relation s).rank := (Nat.succ_pos _).trans_le (rank_sandwich hd a n M).1
  have q : 0 < s.card := card_pos.mpr ⟨_,empty_observed hd a n M⟩
  exact ⟨fun e => (full_rank_iff s).mp (equal_share_count hD p q e),
    fun h => congrArg (share D) (restore_rank s h)⟩

/-- Even requiring only one direction, and only adjacent ticks, suffices. -/
theorem adjacent_selection (hd : 2 ≤ d) (hD : 0 < D) :
    (∃ v, Stable d hd v) ∧
    (∃ a : ℕ, (∀ M : ℕ, NoExtra (observations d hd a 0 M) Prod.fst D) ∨
      (∀ M : ℕ, NoExtra (observations d hd a 0 M) Prod.snd D)) ↔ d = 3 := by
  constructor
  · rintro ⟨h,a,k⟩
    have := above_two hd h
    by_contra e
    obtain ⟨m,q⟩ := higher_both_fail hd (by omega) hD a 0
    exact k.elim (fun u => (q m le_rfl).1 (u m)) (fun u => (q m le_rfl).2.1 (u m))
  intro e
  obtain ⟨u,N,v⟩ := (reversible_selection hd).mpr e
  exact ⟨u,N,.inl (fun M => ((free_both_iff_restore hD _).mpr (v N le_rfl 0 M)).1)⟩

/-- All rolling blocks of three sufficiently late cubic readings
    have a unique earlier and a unique later value at each middle value. -/
theorem middle_determines (hd : 2 ≤ d) (h : Single d hd) :
    ∃ N, ∀ a ≥ N, ∀ u v : Tape, Legal d hd u → Legal d hd v →
      target d hd (a+1) u = target d hd (a+1) v →
      target d hd a u = target d hd a v ∧ target d hd (a+2) u = target d hd (a+2) v := by
  obtain ⟨N,f⟩ := h
  refine ⟨N,fun a l u v hu hv e => ?_⟩
  obtain ⟨g,k⟩ := f (a+1) (by omega)
  have c := (k hu).symm.trans ((congrArg g e).trans (k hv))
  have z (i : ℕ) := (future_eq hd hu i).symm.trans
    ((congrArg (futureCount d hd i) c).trans (future_eq hd hv i))
  exact ⟨z _,z _⟩

end
end PDT.Space
