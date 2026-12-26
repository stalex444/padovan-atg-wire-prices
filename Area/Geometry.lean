module
public import Area.Cuts
public import Recovery

@[expose] public section
/- Twice the signed area of the step path closed by a straight chord.
   p, u and v are the alternating pair weights of ab, bc and ca. -/
namespace PDT.PadovanArea
open PDT.Padovan Letter
open PDT.Recovery (Plastic box)

noncomputable def first (p u v : ℝ) (w : Word) : Letter → ℝ
  | a => p * w.count b - v * w.count c
  | b => u * w.count c - p * w.count a
  | c => v * w.count a - u * w.count b

noncomputable def area (p u v : ℝ) : Word → ℝ
  | [] => 0
  | x::w => first p u v w x + area p u v w

theorem snoc (p u v : ℝ) (w : Word) (y : Letter) :
    area p u v (w ++ [y]) = area p u v w - first p u v w y := by
  induction w with
  | nil => cases y <;> simp [area,first]
  | cons x w ih =>
    rw [List.cons_append,area,ih,area]
    cases x <;> cases y <;> simp [first] <;> ring

theorem mirror (p u v : ℝ) (w : Word) :
    area p u v w.reverse = -area p u v w := by
  induction w with
  | nil => simp [area]
  | cons x w ih =>
    rw [List.reverse_cons,snoc,ih,area]
    cases x <;> simp [first] <;> ring

theorem scale (p u v t : ℝ) (w : Word) :
    area (t*p) (t*u) (t*v) w = t * area p u v w := by
  induction w with
  | nil => simp [area]
  | cons x w ih =>
    rw [area,area,ih]
    cases x <;> simp [first] <;> ring

theorem counts (w : Word) :
    (S w).count a = w.count c ∧
    (S w).count b = w.count a + w.count c ∧ (S w).count c = w.count b := by
  induction w with
  | nil => simp
  | cons x w ih =>
    obtain ⟨e,f,g⟩ := ih
    cases x <;> simp [s,e,f,g] <;> omega

theorem expansion (p u v : ℝ) (w : Word) :
    area p u v (S w) = area u (v-u) p w + p * w.count c := by
  induction w with
  | nil => simp [area]
  | cons x w ih =>
    obtain ⟨e,f,g⟩ := counts w
    cases x <;> simp [s,area,first,e,f,g,ih] <;> ring

noncomputable def signed (r : ℝ) := area 1 (r^2-1) r

theorem renewal {r : ℝ} (h : Plastic r) (w : Word) :
    signed r (S w) = (r^2-1) * signed r w + w.count c := by
  unfold signed
  rw [expansion,← scale,one_mul,mul_one]
  have he : (r^2-1)*r = 1 := by linear_combination h.2
  have hf : (r^2-1)*(r^2-1) = r - (r^2-1) := by linear_combination r * h.2
  rw [he,hf]

noncomputable def floorArea (r : ℝ) := 3 * (r^2-1) - 2
def leastWord : Word := [b,a,b,b,c,a]

def shortOut : List Word := [[a,b,a,b],[a,b,a,b,b],[a,b,b,c],[a,b,b,c,a],[a,b,c,a],[a,b,c,a,b],[a,b,c,a,b,a],[b,a,b,b],[b,a,b,b,c],[b,a,b,b,c,a],[b,b,c,a],[b,b,c,a,b],[b,b,c,b],[b,b,c,c],[b,b,c,c,a],[b,c,a,b],[b,c,a,b,a],[b,c,a,b,a,b],[b,c,c,a],[c,a,b,a],[c,a,b,a,b],[c,a,b,b],[c,a,b,c],[c,a,b,c,a],[c,c,a,b],[c,c,a,b,a]]

set_option maxHeartbeats 1500000 in
theorem short_table : ∀ v ∈ F5, v.length ≤ 3 → ∀ l r : Bool,
    parent l r v ∈ F5 → 4 ≤ (child l r v).length → child l r v ∈ shortOut := by
  decide

set_option maxHeartbeats 2000000 in
theorem short_bound {r : ℝ} (h : Plastic r) {u : Word} (hu : u ∈ shortOut) :
    (floorArea r < signed r u ∨ u = leastWord) ∧
    (u.count c = 0 → 1 ≤ signed r u) := by
  obtain ⟨lo,hi,lq,hq⟩ := box h
  simp only [shortOut, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals norm_num [List.count_cons,beq_iff_eq,floorArea,signed,area,first,leastWord]
  all_goals linarith

theorem witness {r : ℝ} (_ : Plastic r) :
    leastWord <:+: S^[11] [a] ∧ signed r leastWord = floorArea r := by
  constructor
  · exact ⟨[c,a],[b,b,c,b,c,c,a,b],by decide⟩
  · norm_num [List.count_cons,beq_iff_eq,signed,area,first,leastWord,floorArea]
    ring

theorem contains_b {w : Word} {n : ℕ} (h : w <:+: S^[n] [a]) (hl : 4 ≤ w.length) :
    1 ≤ w.count b := by
  have cert : ∀ v ∈ F5, v.length = 4 → 1 ≤ v.count b := by decide
  have hm := factors_complete _ _ ((List.take_prefix 4 w).isInfix.trans h) (by simp)
  have H := cert _ hm (by rw [List.length_take,min_eq_left hl])
  have H' := congrArg (List.count b) (List.take_append_drop 4 w)
  rw [List.count_append] at H'
  omega

theorem four_margin {r : ℝ} (h : Plastic r) {w : Word} {n : ℕ}
    (hw : w <:+: S^[n] [a]) (hl : w.length = 4) : r^2-1 ≤ signed r w := by
  have hh := factors_complete _ _ hw (by omega)
  have H : w ∈ F5.filter (fun t => t.length == 4) := by simp [hh,hl]
  have tab : F5.filter (fun t => t.length == 4) =
    [[a,b,a,b],[a,b,b,c],[a,b,c,a],[b,a,b,b],[b,b,c,a],[b,b,c,b],[b,b,c,c],[b,c,a,b],[b,c,b,c],[b,c,c,a],[c,a,b,a],[c,a,b,b],[c,a,b,c],[c,b,c,c],[c,c,a,b]] := by decide
  rw [tab] at H
  obtain ⟨lo,hi,lq,hq⟩ := box h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at H
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals norm_num [List.count_cons,beq_iff_eq,signed,area,first] <;> linarith

end PDT.PadovanArea
