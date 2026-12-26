module
public import PdtChirality

@[expose] public section

/- Decompose a factor at the two substitution cuts. The only partial
   block on the left is b, on the right a. Each comes from a c. -/
namespace PDT.PadovanArea
open PDT.Padovan Letter
abbrev Word := List Letter

def bit (t : Bool) (z : Letter) : Word := if t then [z] else []
def parent (l r : Bool) (w : Word) := bit l c ++ w ++ bit r c
def child (l r : Bool) (w : Word) := bit l b ++ S w ++ bit r a

theorem prefix_cut (z u : Word) (h : u <+: S z) :
    ∃ (v : Word) (r : Bool), v ++ bit r c <+: z ∧ u = S v ++ bit r a := by
  induction z generalizing u with
  | nil =>
    rw [S_nil, List.prefix_nil] at h
    exact ⟨[], false, List.prefix_rfl, h⟩
  | cons x z ih =>
    rw [S_cons] at h
    by_cases hlen : (s x).length ≤ u.length
    · have pre : s x <+: u :=
        List.prefix_of_prefix_length_le (List.prefix_append _ _) h hlen
      obtain ⟨t,rfl⟩ := pre
      obtain ⟨v,r,hv,ht⟩ := ih t ((List.prefix_append_right_inj (s x)).mp h)
      exact ⟨x::v,r,List.cons_prefix_cons.mpr ⟨rfl,hv⟩,by simp [ht]⟩
    · cases u with
      | nil => exact ⟨[],false,List.nil_prefix,rfl⟩
      | cons i t =>
        cases x <;> simp only [s,List.length_cons,List.length_nil] at hlen <;> try omega
        have : t = [] := List.length_eq_zero_iff.mp (by omega)
        subst t
        have hi : i = a := (List.cons_prefix_cons.mp h).1
        subst i
        exact ⟨[],true,⟨z,rfl⟩,rfl⟩

theorem factor_cut (z u : Word) (h : u <:+: S z) (hl : 4 ≤ u.length) :
    ∃ (v : Word) (l r : Bool), parent l r v <:+: z ∧ u = child l r v := by
  induction z with
  | nil =>
    have := h.length_le
    change u.length ≤ 0 at this
    omega
  | cons x z ih =>
    rw [S_cons] at h
    rcases infix_append_split h with h1|h2|⟨j,k,he,hpos,hj,hk⟩
    · have := h1.length_le.trans (length_s_le x)
      omega
    · obtain ⟨v,l,r,hv,hu⟩ := ih h2
      exact ⟨v,l,r,List.infix_cons hv,hu⟩
    · obtain ⟨v,r,hv,hk'⟩ := prefix_cut z k hk
      have hp : x :: (v ++ bit r c) <+: x :: z := List.cons_prefix_cons.mpr ⟨rfl,hv⟩
      by_cases eq : j.length = (s x).length
      · have hj' := hj.eq_of_length eq
        exact ⟨x::v,false,r,hp.isInfix,by simp [he,hj',hk',child,bit]⟩
      · have hb := hj.length_le
        cases x <;> simp [s] at hb eq <;> try omega
        have len : j.length = 1 := by omega
        have bj : j = [b] :=
          List.suffix_of_suffix_length_le hj (show [b] <:+ s c from ⟨[a],rfl⟩)
            (by simp [len]) |>.eq_of_length (by simp [len])
        exact ⟨v,true,r,hp.isInfix,by simp [he,bj,hk',child,bit]⟩

def score (w : Word) : ℤ := 2 * (w.count b : ℤ) - w.count a - w.count c
def wt : Letter → ℤ | a => -1 | b => 2 | c => -1

theorem score_cons (x : Letter) (w : Word) : score (x::w) = wt x + score w := by
  cases x <;> simp [score, wt] <;> ring

/-- Lower bound on the score of a string ending in c and of length at
    least six, indexed by the first four letters. -/
def pot : Word → ℤ
  | [a,b,a,b] => 2
  | [a,b,b,c] => 1
  | [a,b,c,a] => 1
  | [b,a,b,b] => 3
  | [b,b,c,a] => 4
  | [b,b,c,b] => 3
  | [b,b,c,c] => 2
  | [b,c,a,b] => 2
  | [b,c,b,c] => 1
  | [b,c,c,a] => 0
  | [c,a,b,a] => 1
  | [c,a,b,b] => 0
  | [c,a,b,c] => 0
  | [c,b,c,c] => -1
  | [c,c,a,b] => -1
  | _ => -1

theorem local_step : ∀ u ∈ F5, u.length = 5 →
    pot (u.take 4) ≤ wt (u.headD a) + pot u.tail := by decide

theorem local_base : ∀ u ∈ F5, u.length = 5 → u.tail ++ [c] ∈ F5 →
    pot (u.take 4) ≤ score (u ++ [c]) := by decide

theorem suffix_bound (n : ℕ) (v : Word) (h : v ++ [c] <:+: S^[n] [a])
    (len : 5 ≤ v.length) : pot (v.take 4) ≤ score (v ++ [c]) := by
  induction v with
  | nil => simp at len
  | cons x w ih =>
    have hv : (x :: w) <:+: S^[n] [a] := List.infix_append_left.trans h
    have hw : w ++ [c] <:+: S^[n] [a] :=
      (show w ++ [c] <:+: x :: (w ++ [c]) from ⟨[x],[],by simp⟩).trans h
    by_cases hw5 : w.length < 5
    · have he : w.length = 4 := by simp at len; omega
      exact local_base _ (factors_complete _ _ hv (by simp [he])) (by simp [he])
        (factors_complete _ _ hw (by simp [he]))
    · have h5 := factors_complete _ _ ((List.take_prefix 5 (x::w)).isInfix.trans hv)
        (by simp)
      have ht := local_step _ h5 (by simp [List.length_take]; omega)
      have h1 : pot ((x::w).take 4) ≤ wt x + pot (w.take 4) := by
        simpa [List.take_succ_cons, List.take_take] using ht
      rw [List.cons_append,score_cons]
      exact le_trans h1 (add_le_add_right (ih hw (by omega)) _)

theorem two_cuts (n : ℕ) (w : Word) (h : c :: (w ++ [c]) <:+: S^[n] [a])
    (len : 4 ≤ w.length) : w.count a + w.count c + 1 ≤ 2 * w.count b := by
  have bnd := suffix_bound n (c::w) h (by simp; omega)
  have hmin : ∀ t ∈ F5, (-1:ℤ) ≤ pot t := by decide
  have hmem := factors_complete n _ ((List.take_prefix 4 (c::w)).isInfix.trans
    (List.infix_append_left.trans (show (c::w) ++ [c] <:+: S^[n] [a] from h))) (by simp)
  have hh := le_trans (hmin _ hmem) bnd
  simp [score,List.count_append] at hh
  omega

theorem right_cut (n : ℕ) (w : Word) (h : w ++ [c] <:+: S^[n] [a]) :
    w.count a ≤ w.count b := by
  induction w using List.twoStepInduction with
  | nil => simp
  | singleton x =>
    have ht := factors_complete n _ h (by simp)
    cases x
    · exact False.elim ((by decide : [a,c] ∉ F5) ht)
    · simp
    · simp
  | cons_cons x y w ih1 ih2 =>
    have ht : (y::w) ++ [c] <:+: S^[n] [a] :=
      (show (y::w) ++ [c] <:+: (x::y::w) ++ [c] from ⟨[x],[],by simp⟩).trans h
    have ht' : w ++ [c] <:+: S^[n] [a] :=
      (show w ++ [c] <:+: (x::y::w) ++ [c] from ⟨[x,y],[],by simp⟩).trans h
    have hxy := factors_complete n [x,y] ((show [x,y] <:+: (x::y::w) ++ [c] from
      ⟨[],w++[c],rfl⟩).trans h) (by simp)
    have full := ih1 ht'
    have tail := ih2 y ht
    cases x
    · have hy : y = b := by
        cases y
        · exact False.elim ((by decide : [a,a] ∉ F5) hxy)
        · rfl
        · exact False.elim ((by decide : [a,c] ∉ F5) hxy)
      subst y
      simp; omega
    · simp; omega
    · simp; omega

end PDT.PadovanArea
