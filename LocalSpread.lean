module
public import ExactRecorder

@[expose] public section

namespace PDT.Space
open ClockSelection
noncomputable section
variable {P : Tape → Prop} {j : Weight} {B M d : ℕ}

def LocalBound (P : Tape → Prop) (j : Weight) (B M : ℕ) :=
  ∀ ⦃u v : Tape⦄, P u → P v → u.length = v.length → 2*v.length ≤ M →
    mass j v ≤ mass j u + B

theorem local_spread (l : Language P) {s : Book} (c : Covers P j M s) :
    LocalBound P j (4*s.card/(M+1)) M := by
  intro u v a b e m
  have q := spread l c a b e (by omega)
  have k : (mass j v - mass j u) * (M+1) ≤ 4*s.card := by
    calc
      _ ≤ (mass j v - mass j u) * (2*(M-u.length+1)) := by gcongr;omega
      _ = 2*((M-u.length+1) * (mass j v - mass j u)) := by ring
      _ ≤ _ := by omega
  have t := (Nat.le_div_iff_mul_le (by omega : 0 < M+1)).mpr k
  omega

theorem local_portions (l : Language P) (h : LocalBound P j B M)
    {u : Tape} (hu : P u) (hs : 2*u.length ≤ M) (k : ℕ) {w : Tape} (hw : P w) (e : w.length = k*u.length) :
    k*mass j u ≤ mass j w + k*B ∧ mass j w ≤ k*mass j u + k*B := by
  induction k generalizing w with
  | zero =>
    rw [Nat.zero_mul,List.length_eq_zero_iff] at e
    simp [e,mass]
  | succ k ih =>
    rw [Nat.succ_mul] at e
    have t := l.sub hw (List.take_prefix u.length w).isInfix
    have v := l.sub hw (List.drop_suffix u.length w).isInfix
    have ulen : (w.take u.length).length = u.length := List.length_take_of_le (by omega)
    have b := h t hu ulen hs
    have c := h hu t ulen.symm (by omega)
    have m := ih v (by rw [List.length_drop];omega)
    have q := congrArg (mass j) (List.take_append_drop u.length w)
    rw [mass_add] at q
    rw [Nat.succ_mul,Nat.succ_mul]
    omega

theorem local_compare (l : Language P) (h : LocalBound P j B M)
    {u v : Tape} (a : P u) (b : P v) (ha : 2*u.length ≤ M) (hb : 2*v.length ≤ M) :
    v.length * mass j u ≤ u.length * mass j v + u.length*B + v.length*B := by
  have nil := l.sub a (List.take_prefix 0 u).isInfix
  simp only [List.take_zero] at nil
  obtain ⟨w,hw,p⟩ := l.more nil (v.length * u.length)
  simp only [List.nil_append] at p
  have t := local_portions l h a ha v.length p hw
  have z := local_portions l h b hb u.length p (hw.trans (Nat.mul_comm _ _))
  omega

theorem local_slope (l : Language P) (h : LocalBound P j B M) {u₀ : Tape}
    (hp : P u₀) (pp : 0 < u₀.length) (pM : 2*u₀.length ≤ M) :
    ∃ t : ℝ, ∀ w : Tape, P w → 0 < w.length → 2*w.length ≤ M →
        |(mass j w : ℝ) - t*w.length| ≤ B := by
  let A := {z : ℝ | ∃ w : Tape, P w ∧ 0 < w.length ∧ 2*w.length ≤ M ∧
    z = ((mass j w : ℝ) - B) / w.length}
  have ne : A.Nonempty := ⟨_,u₀,hp,pp,pM,rfl⟩
  have ub {v : Tape} (hv : P v) (pv : 0 < v.length) (vh : 2*v.length ≤ M) :
      ∀ z ∈ A, z ≤ ((mass j v : ℝ) + B) / v.length := by
    rintro z ⟨u,hu,pu,uh,rfl⟩
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have e : (v.length : ℝ) * mass j u ≤
        (u.length : ℝ) * mass j v + u.length*(B : ℝ) + v.length*(B : ℝ) := by
      exact_mod_cast local_compare l h hu hv uh vh
    linarith only [e]
  have bd : BddAbove A := ⟨_,ub hp pp pM⟩
  refine ⟨sSup A,fun w hw pw wh => ?_⟩
  have x : ((mass j w : ℝ) - B) / w.length ≤ sSup A :=
    le_csSup bd ⟨w,hw,pw,wh,rfl⟩
  have y := csSup_le ne (ub hw pw wh)
  have t : 0 < (w.length : ℝ) := by positivity
  rw [abs_le]
  constructor <;> linarith only [(div_le_iff₀ t).mp x,(le_div_iff₀ t).mp y]

theorem length_upper (hd : 2 ≤ d) {r : ℝ} (hr : 1 < r) (he : r^d = r+1)
    (i : ℕ) : sizeAt d hd i ≤ r^i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i<d
    · rw [(sizes hd).init i hi];exact one_le_pow₀ hr.le
    obtain ⟨k,rfl⟩ : ∃ k, i=k+d := ⟨i-d,by omega⟩
    rw [(sizes hd).step,pow_add,he]
    have a := ih k (by omega)
    have b := ih (k+1) (by omega)
    rw [pow_succ] at b
    linarith only [a,b]

theorem finite_slope (hd : 2 ≤ d) {n k M : ℕ} {s : Book} (h : Pairs d hd n M s)
    {r : ℝ} (hr : 1 < r) (he : r^d = r+1) (room : 2*r^(k+d) ≤ M) :
    ∃ D K : ℝ, 0 ≤ K ∧ ((M:ℝ)+1)*K ≤ 4*s.card*((2:ℝ)^(n+1)+1) ∧
      ∀ i < d, |sizeAt d hd (k+i+(n+1)) - D*sizeAt d hd (k+i)| ≤ K := by
  obtain ⟨t,b,c⟩ := expand_book hd h
  have fit (i : ℕ) (hi : i ≤ k+d) : 2*(family d hd i).length ≤ M := by
    have li := (length_upper hd hr he i).trans (pow_le_pow_right₀ hr.le hi)
    unfold sizeAt at li
    exact_mod_cast (show 2*((family d hd i).length : ℝ) ≤ (M:ℝ) by linarith only [room,li])
  obtain ⟨D,u⟩ := local_slope (language hd) (local_spread (language hd) c)
    (full hd 0) (nonempty hd 0) (fit _ (by omega))
  let K := 4*t.card/(M+1)
  refine ⟨D,K,Nat.cast_nonneg _,?_,?_⟩
  · have q : (M+1)*K ≤ 4*s.card*(2^(n+1)+1) := by
      rw [Nat.mul_comm (M+1)]
      apply (Nat.div_mul_le_self _ _).trans
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ b
    exact_mod_cast q
  intro i hi
  have a := u _ (full hd (k+i)) (nonempty hd (k+i)) (fit _ (by omega))
  rw [← as_mass hd (full hd (k+i)) n] at a
  unfold target at a
  rw [on_tile] at a
  exact a
end

end PDT.Space
