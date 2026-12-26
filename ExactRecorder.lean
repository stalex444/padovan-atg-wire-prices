module
public import RecordSpace

@[expose] public section

namespace PDT.Space
noncomputable section
open ClockSelection Padovan Padovan.Letter
open PadovanArea (Word signed area first)
open Recovery (Plastic)
variable {d : ℕ}

abbrev Steps := ℕ → Plane
def finish (v : Steps) (w : Tape) := (w.map v).sum
def area2 (v : Steps) : Tape → ℝ
  | [] => 0
  | i::w => det (v i) (finish v w) + area2 v w

theorem finish_add (v : Steps) (w z : Tape) :
    finish v (w++z) = finish v w + finish v z := by simp [finish]

theorem area2_add (v : Steps) (w z : Tape) :
    area2 v (w++z) = area2 v w + area2 v z + det (finish v w) (finish v z) := by
  induction w with
  | nil => simp [area2,finish,det]
  | cons x w ih =>
    rw [List.cons_append,area2,area2,ih,finish_add]
    simp [finish,det];ring

def Stable (d : ℕ) (hd : 2 ≤ d) (v : Steps) :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ w : Tape, Legal d hd w →
    let u := nextWord d hd n w
    let z := nextWord d hd (n+1) w
    |area2 v (u++z) - (target d hd n w : ℝ)| < ε ∧
    |area2 v (z++u) - (target d hd n w : ℝ)| < ε

theorem exact_tiles (hd : 2 ≤ d) (v : Steps) :
    Tiles d (sizeAt d hd) (fun i => area2 v (family d hd i))
      (fun i => finish v (family d hd i)) := by
  refine ⟨sizes hd,?_,?_,?_⟩
  · intro i hi
    rw [family,ite_eq_left hi];simp [area2,finish,det]
  · intro n; rw [split_family hd,finish_add]
  · intro n; rw [split_family hd,area2_add]

theorem necessary_test (hd : 2 ≤ d) {v : Steps} (h : Stable d hd v) :
    ∃ N, Both d (sizeAt d hd) (fun i => area2 v (family d hd i))
      (fun i => finish v (family d hd i)) N (1/2) := by
  obtain ⟨N,e⟩ := h (1/2) (by norm_num)
  refine ⟨N,fun n hn => ?_⟩
  have t := e n hn _ (full hd 0)
  simp only [target,on_tile,zero_add] at t
  constructor
  · simp only [split_family hd];exact t.1.le
  · have q := t.2.le
    have rev (x y : Tape) : area2 v (y++x) =
        area2 v x + area2 v y - det (finish v x) (finish v y) := by
      rw [area2_add];unfold det;ring
    rw [rev] at q
    exact q

theorem necessary_area (hd : 2 ≤ d) {v : Steps} (h : Stable d hd v) : AreaTest d := by
  obtain ⟨N,q⟩ := necessary_test hd h
  exact ⟨_,_,_,N,exact_tiles hd v,q⟩

def steps (r : ℝ) : Steps
  | 0 => (1,0)
  | 1 => (-r,1)
  | 2 => (1,-r)
  | _+3 => 0

theorem cubic_end (r : ℝ) (w : Word) :
    finish (steps r) (w.map index) =
      (OrderRecord.vx r w,OrderRecord.vy r w) := by
  induction w with
  | nil => ext <;> simp [finish,OrderRecord.vx_eq,OrderRecord.vy,PadovanArea.residual]
  | cons x w ih =>
    change steps r (index x) + finish (steps r) (w.map index) = _
    rw [ih]
    cases x <;> ext <;> simp [index,steps,OrderRecord.vx_eq,OrderRecord.vy,PadovanArea.residual] <;> ring

theorem cubic_area (r : ℝ) (w : Word) :
    area2 (steps r) (w.map index) = signed r w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.map_cons,area2,cubic_end,ih]
    cases x <;> simp [det,steps,index,OrderRecord.vx_eq,OrderRecord.vy,PadovanArea.residual,
      signed,area,first] <;> ring

theorem cubic_stable {r : ℝ} (hr : Plastic r) : Stable 3 (by decide) (steps r) := by
  intro ε he
  obtain ⟨N,h⟩ := all_factors hr he
  refine ⟨N,fun n hn w hw => ?_⟩
  obtain ⟨k,p⟩ := hw
  rw [same_family,List.infix_map_iff] at p
  obtain ⟨u,g,rfl⟩ := p
  have e := h n hn k u g
  simp only [joined,← Function.iterate_succ_apply] at e
  simp only [target,same_image,← List.map_append,cubic_area,List.length_map]
  exact e

/-- Uniform correctness and bounded extra storage select the cubic. -/
theorem record_minimum (hd : 2 ≤ d) :
    (∃ v, Stable d hd v) ∧ LinearSpace d hd ↔ d = 3 := by
  constructor
  · rintro ⟨⟨v,h⟩,s⟩
    exact degree hd (necessary_area hd h) s
  rintro rfl
  obtain ⟨r,hr⟩ := FamilyBoundaries.family_root_exists (by decide : 2 ≤ 3)
  exact ⟨⟨_,cubic_stable hr⟩,single_linear hd cubic_single⟩

/-- Uniform correctness and one settled integer select the same cubic. -/
theorem single_minimum (hd : 2 ≤ d) :
    (∃ v, Stable d hd v) ∧ Single d hd ↔ d = 3 := by
  constructor
  · rintro ⟨⟨v,h⟩,s⟩
    exact degree hd (necessary_area hd h) (single_linear hd s)
  rintro rfl
  obtain ⟨r,hr⟩ := FamilyBoundaries.family_root_exists (by decide : 2 ≤ 3)
  exact ⟨⟨_,cubic_stable hr⟩,cubic_single⟩

/-- The selected determinant weights are forced, including the scale. -/
theorem fixed_weights {r : ℝ} (hr : Plastic r) {v : Steps}
    (h : Stable 3 (by decide) v) :
    det (v 0) (v 1) = 1 ∧ det (v 1) (v 2) = 1/r ∧ det (v 2) (v 0) = r := by
  obtain ⟨N,q⟩ := necessary_test _ h
  have t := forced_weights hr (exact_tiles (by decide : 2 ≤ 3) v) q
  have a (i : ℕ) (hi : i < 3) : finish v (family 3 (by decide) i) = v i := by
    rw [family,ite_eq_left hi];simp [finish]
  simp only [a 0 (by decide),a 1 (by decide),a 2 (by decide)] at t
  exact t

end

end PDT.Space
