module
public import AdjacentWindows

@[expose] public section

namespace PDT.Space
noncomputable section
open Finset
variable {X : Type}

def Together (f g : X → ℕ) : X → ℕ := fun x => Nat.pair (f x) (g x)

def Determines (f g : X → ℕ) : Prop := ∀ x y, f x = f y → g x = g y

theorem paired_equal (f g : X → ℕ) (x y : X) :
    Together f g x = Together f g y ↔ f x = f y ∧ g x = g y := Nat.pair_eq_pair

variable [Fintype X]

def tapCount (f : X → ℕ) (x : X) : ℕ := #{y : X | f y = f x}

/-- Entropy in nats for the uniform source. -/
def tapEntropy (f : X → ℕ) : ℝ :=
  Real.log (Fintype.card X) - (∑ x, Real.log (tapCount f x)) / Fintype.card X

theorem tap_count_pos (f : X → ℕ) (x : X) : 0 < tapCount f x :=
  card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem entropy_mono {f g : X → ℕ} (h : Determines f g) : tapEntropy g ≤ tapEntropy f := by
  unfold tapEntropy
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  have e : tapCount f x ≤ tapCount g x := by
    apply card_le_card
    intro y m
    exact mem_filter.mpr ⟨mem_univ _,h y x (mem_filter.mp m).2⟩
  exact Real.log_le_log (by exact_mod_cast tap_count_pos f x) (by exact_mod_cast e)

theorem entropy_complete {f : X → ℕ} (h : Function.Injective f) :
    tapEntropy f = Real.log (Fintype.card X) := by
  classical
  have one (x : X) : tapCount f x = 1 := by
    unfold tapCount
    have eq : (univ.filter fun y : X => f y = f x) = ({x} : Finset X) := by
      ext y
      simp [h.eq_iff]
    rw [eq,card_singleton]
  simp [tapEntropy,one]

theorem entropy_collision {f : X → ℕ} {x y : X} (ne : x ≠ y) (e : f x = f y) :
    tapEntropy f ≤ Real.log (Fintype.card X) - 2 * Real.log 2 / Fintype.card X := by
  classical
  have pair (j : X) (u : f j = f y) : Real.log 2 ≤ Real.log (tapCount f j) := by
    have c : 2 ≤ tapCount f j := by
      rw [← card_pair ne]
      apply card_le_card
      intro i hi
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact e.trans u.symm
      · exact u.symm
    exact Real.log_le_log (by norm_num) (by exact_mod_cast c)
  unfold tapEntropy
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show ({x,y} : Finset X) ⊆ univ from subset_univ _)
    (fun i _ _ => Real.log_nonneg (by exact_mod_cast (show 1 ≤ tapCount f i from tap_count_pos f i))))
  rw [sum_pair ne,two_mul]
  exact add_le_add (pair x e) (pair y rfl)

/-- Normalized prices at a common upper point. E ranges over price tables of
    extensions of the lower source. No converse or exact entropy assumption.
    Each field is an explicit premise, justified in the accompanying note. -/
structure TapSystem (X : Type) [Fintype X] where
  base : (X → ℕ) → ℝ
  extensions : Set ((X → ℕ) → ℝ)
  source : base ∈ extensions
  attach : ∀ h : X → ℕ, (fun r => base (Together h r)) ∈ extensions
  control : ∀ V ∈ extensions, ∀ f g : X → ℕ, Determines f g → V g ≤ V f
  full : ∀ f : X → ℕ, Function.Injective f → base f = Real.log (Fintype.card X)
  upper : ∀ f : X → ℕ, base f ≤ tapEntropy f

def SuppliedTap (A : TapSystem X) (f g : X → ℕ) : Prop :=
  ∀ V ∈ A.extensions, V (Together f g) = V f

theorem supply_from_control (A : TapSystem X) {f g : X → ℕ} (h : Determines f g) :
    SuppliedTap A f g := by
  intro V v
  exact le_antisymm (A.control V v f _ (fun x y e => (paired_equal f g x y).mpr
    ⟨e,h x y e⟩)) (A.control V v _ f (fun x y e => ((paired_equal f g x y).mp e).1))

/-- Collapse just the indistinguishable pair at the upper point.
    The lower copy of the entire assignment is unchanged. -/
theorem witness_label {g : X → ℕ} {x y : X} (d : g x ≠ g y) :
    ∃ h : X → ℕ, h x = h y ∧ Function.Injective (Together h g) := by
  classical
  let i (u : X) := ((Fintype.equivFin X) u).val
  have inj : Function.Injective i := fun _ _ e => (Fintype.equivFin X).injective (Fin.ext e)
  let h (u : X) := if u = x then i y else i u
  refine ⟨h,by simp [h],?_⟩
  intro u v eq
  obtain ⟨a,b⟩ := (paired_equal h g u v).mp eq
  unfold h at a
  split_ifs at a with hu hv hv
  · exact hu.trans hv.symm
  · obtain rfl := inj a
    exact (d (by rwa [hu] at b)).elim
  · have hy := inj a
    exact (d (by rw [hy,hv] at b;exact b.symm)).elim
  · exact inj a

theorem charged_extension (A : TapSystem X) {f g : X → ℕ} {x y : X}
    (e : f x = f y) (d : g x ≠ g y) :
    ∃ V ∈ A.extensions,
      2 * Real.log 2 / Fintype.card X ≤ V (Together f g) - V f := by
  obtain ⟨h,hxy,u⟩ := witness_label d
  have t : Function.Injective (Together h (Together f g)) := by
    intro a b v
    obtain ⟨p,q⟩ := (paired_equal h _ a b).mp v
    exact u ((paired_equal h g a b).mpr ⟨p,((paired_equal f g a b).mp q).2⟩)
  have ne : x ≠ y := fun h => d (congrArg g h)
  have c := (A.upper (Together h f)).trans
    (entropy_collision ne ((paired_equal h f x y).mpr ⟨hxy,e⟩))
  refine ⟨_,A.attach h,?_⟩
  rw [A.full _ t]
  linarith only [c]

theorem tap_supply_iff (A : TapSystem X) (f g : X → ℕ) :
    SuppliedTap A f g ↔ Determines f g := by
  refine ⟨?_,supply_from_control A⟩
  intro u x y e
  by_contra d
  obtain ⟨V,v,h⟩ := charged_extension A e d
  rw [u V v,sub_self] at h
  let : Nonempty X := ⟨x⟩
  have t := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have m : 0 < (Fintype.card X:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=X))
  exact (not_le.mpr (by positivity)) h

/-- An explicit consistency model for the interface, not the construction
    of a geometric tensor functional. -/
def entropySystem (X : Type) [Fintype X] : TapSystem X where
  base := tapEntropy
  extensions := {V | V = tapEntropy ∨ ∃ h : X → ℕ, V = fun r => tapEntropy (Together h r)}
  source := Or.inl rfl
  attach := fun h => Or.inr ⟨h,rfl⟩
  control := by
    intro V v f g e
    rcases v with rfl | ⟨h,rfl⟩
    · exact entropy_mono e
    exact entropy_mono (fun x y p => by
      obtain ⟨b,c⟩ := (paired_equal h f x y).mp p
      exact (paired_equal h g x y).mpr ⟨b,e x y c⟩)
  full := fun _ => entropy_complete
  upper := fun _ => le_rfl

end
end PDT.Space
