module
public import TemporalRank

@[expose] public section

namespace PDT.Space
noncomputable section
open ClockSelection Finset
variable {d : ℕ}

/-- Integer coefficients on the starting count vector, reduced into an arbitrary ring. -/
def coeffRow (K : Type) [CommRing K] (d : ℕ) (hd : 2 ≤ d) (i : ℕ) : K :=
  (family d hd i).length

theorem row_step (K : Type) [CommRing K] (hd : 2 ≤ d) (i : ℕ) :
    coeffRow K d hd (i+d) = coeffRow K d hd i + coeffRow K d hd (i+1) := by
  simp only [coeffRow,split_family,List.length_append,Nat.cast_add]

theorem row_initial (K : Type) [CommRing K] (hd : 2 ≤ d) {i : ℕ} (e : i < d) :
    coeffRow K d hd i = 1 := by
  rw [coeffRow,family,ite_eq_left e];simp

theorem rewind_zero {K : Type} [CommRing K] (hd : 2 ≤ d) (g : ℕ → K)
    (r : ∀ i, g (i+d) = g i + g (i+1)) (t : ℕ)
    (h : ∀ j < d, g (t+j) = 0) : ∀ j < d, g j = 0 := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    apply ih
    intro j l
    cases j with
    | zero =>
      have u := h 0 (by omega)
      have v := h (d-1) (by omega)
      rw [show t.succ+(d-1)=t+d by omega,r] at v
      rw [Nat.add_zero] at u
      rw [Nat.add_zero]
      simpa [u] using v
    | succ k => simpa [show t.succ+k=t+k.succ by omega] using h k (by omega)

/-- No nonzero linear combination of d consecutive rows vanishes,
    even after reduction to any positive characteristic. -/
theorem block_independent {K : Type} [CommRing K] (hd : 2 ≤ d) (t : ℕ) (c : Fin d → K)
    (h : ∀ j < d, ∑ i : Fin d, c i * coeffRow K d hd (t+j+i.val) = 0) :
    ∀ i, c i = 0 := by
  let : NeZero d := ⟨by omega⟩
  let L := coeffRow K d hd
  let g (j : ℕ) := ∑ i : Fin d, c i * L (j+i.val)
  have recg (j : ℕ) : g (j+d) = g j + g (j+1) := by
    unfold g
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show j+d+i.val=j+i.val+d by omega,show j+1+i.val=j+i.val+1 by omega,
      show L (j+i.val+d)=L (j+i.val)+L (j+i.val+1) from row_step K hd _,mul_add]
  have z := rewind_zero hd g recg t h
  have delta (j : ℕ) (l : j+1 < d) (i : Fin d) :
      L (j+1+i.val) - L (j+i.val) = if i.val+j+1=d then 1 else 0 := by
    have val (k : ℕ) (u : k < d+d-1) : L k = if k<d then 1 else 1+1 := by
      unfold L
      split
      next hi => exact row_initial K hd hi
      next hi =>
        obtain ⟨v,rfl⟩ : ∃ v, k=v+d := ⟨k-d,by omega⟩
        rw [row_step K hd,row_initial K hd (by omega),row_initial K hd (by omega)]
    rw [val _ (by omega),val _ (by omega)]
    split_ifs <;> first | omega | ring
  have tail (i : Fin d) (hi : i ≠ 0) : c i = 0 := by
    let j := d-i.val-1
    have ip : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi
    have l : j+1<d := by unfold j;omega
    have b : g (j+1)-g j = 0 := by rw [z _ l,z j (by omega),sub_zero]
    unfold g at b
    rw [← sum_sub_distrib,sum_eq_single i] at b
    · rw [← mul_sub,delta j l,ite_eq_left (by unfold j;omega),mul_one] at b
      exact b
    · intro k _ ne
      have nv : k.val ≠ i.val := fun e => ne (Fin.ext e)
      rw [← mul_sub,delta j l,ite_eq_right (by unfold j;omega),mul_zero]
    · simp
  intro i
  by_cases e : i = 0
  · subst i
    have f := z 0 (by omega)
    unfold g at f
    rw [sum_eq_single 0] at f
    · unfold L at f
      rw [row_initial K hd (i := 0 + (0 : Fin d).val) (by simp;omega),mul_one] at f
      exact f
    · intro k _ ne;rw [tail k ne,zero_mul]
    · simp
  exact tail i e

/-- Some adjacent-row minor survives over each field. The index pair may
    depend on the field, which suffices for the determinant maximum. -/
theorem adjacent_minor (K : Type) [CommRing K] [Nontrivial K] (hd : 2 ≤ d) (t : ℕ) :
    ∃ i < d, ∃ j < d,
      coeffRow K d hd (t+i) * coeffRow K d hd (t+j+1) -
      coeffRow K d hd (t+i+1) * coeffRow K d hd (t+j) ≠ 0 := by
  let L := coeffRow K d hd
  let f (i j : ℕ) := L i * L (j+1) - L (i+1) * L j
  have hr (j : ℕ) (i : ℕ) : f (i+d) j = f i j + f (i+1) j := by
    unfold f L
    rw [show i+d+1=i+1+d by omega,row_step K hd,row_step K hd]
    ring
  have hc (i : ℕ) (j : ℕ) : f i (j+d) = f i j + f i (j+1) := by
    unfold f L
    rw [show j+d+1=j+1+d by omega,row_step K hd,row_step K hd]
    ring
  by_contra! bad
  have w (i : ℕ) (u : i < d) : ∀ j < d, f (t+i) j = 0 :=
    rewind_zero hd (f (t+i)) (hc _) t (bad i u)
  have q := rewind_zero hd (fun i => f i (d-1)) (hr _) t
    (fun i hi => w i hi (d-1) (by omega)) 0 (by omega)
  change L 0 * L (d-1+1) - L (0+1)*L (d-1) = 0 at q
  unfold L at q
  rw [show d-1+1=0+d by omega,row_step K hd,row_initial K hd (by omega),
    row_initial K hd (by omega),row_initial K hd (by omega)] at q
  simp at q

end
end PDT.Space
