module
public import ProfilePrice

@[expose] public section

namespace PDT.Space
noncomputable section
open ClockSelection
variable {d : ℕ} {D : ℝ}

theorem tgt_add (hd : 2 ≤ d) (n : ℕ) (u v : Tape) :
    target d hd n (u++v) = target d hd n u + target d hd n v := by
  simp [target,nextWord]

theorem tgt_min (hd : 2 ≤ d) (n : ℕ) (w : Tape) : w.length ≤ target d hd n w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    change ([a]++w).length ≤ target d hd n ([a]++w)
    rw [List.length_append,tgt_add]
    exact Nat.add_le_add (by simpa [target,nextWord] using (show 1 ≤ (family d hd (n+1+a)).length from nonempty hd (n+1+a))) ih

theorem tgt_prefix (hd : 2 ≤ d) (n : ℕ) (w : Tape) {i j : ℕ} (e : i ≤ j) (g : j ≤ w.length) :
    target d hd n (w.take i) + (j-i) ≤ target d hd n (w.take j) := by
  conv_rhs => rw [show j = i+(j-i) by omega,List.take_add,tgt_add]
  have t := tgt_min hd n ((w.drop i).take (j-i))
  rw [List.length_take,List.length_drop] at t
  omega

theorem display_floor (hd : 2 ≤ d) {n M : ℕ} {s : Finset ℕ} (h : Display d hd n M s) :
    M+1 ≤ s.card := by
  have a := (language hd).sub (full hd 0) (List.take_prefix 0 _).isInfix
  simp only [List.take_zero] at a
  obtain ⟨w,e,p⟩ := (language hd).more a M
  simp only [List.nil_append] at p
  let f (i : ℕ) := target d hd n (w.take i)
  have u : (Finset.range (M+1)).image f ⊆ s := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact h ((language hd).sub p (List.take_prefix _ _).isInfix) (by rw [List.length_take];omega)
  have b := Finset.card_le_card u
  rw [Finset.card_image_of_injOn,Finset.card_range] at b
  · exact b
  intro i hi j hj ef
  simp only [Finset.mem_coe,Finset.mem_range] at hi hj
  unfold f at ef
  rcases le_total i j with l|l
  · have := tgt_prefix hd n w l (by omega)
    omega
  have := tgt_prefix hd n w l (by omega)
  omega

theorem compose_word (hd : 2 ≤ d) (a b : ℕ) (w : Tape) :
    nextWord d hd b (nextWord d hd a w) = nextWord d hd (a+b) w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change nextWord d hd b (family d hd (a+i) ++ nextWord d hd a w) =
      family d hd (a+b+i) ++ nextWord d hd (a+b) w
    rw [show ∀ x y, nextWord d hd b (x++y) = nextWord d hd b x ++ nextWord d hd b y
      from fun x y => List.flatMap_append,on_tile,ih,show a+i+b=a+b+i by omega]

theorem evolved_legal (hd : 2 ≤ d) (a : ℕ) {w : Tape} (h : Legal d hd w) :
    Legal d hd (nextWord d hd a w) := by
  obtain ⟨k,x,y,e⟩ := h
  refine ⟨k+a,nextWord d hd a x,nextWord d hd a y,?_⟩
  rw [← on_tile,← e]
  simp [nextWord]

/-- Locate the first boundary of a whole image at or beyond a prefix. -/
theorem cut_prefix (hd : 2 ≤ d) (a n : ℕ) {v x : Tape} (hv : Legal d hd v)
    (hx : x <+: nextWord d hd (a+1) v) :
    ∃ i : ℕ, i ≤ v.length ∧ x.length ≤ target d hd a (v.take i) ∧
      (∀ j < i, target d hd a (v.take j) < x.length) ∧
      target d hd a (v.take i) ≤ x.length + 2^(a+1) ∧
      target d hd n x ≤ target d hd (a+1+n) (v.take i) ∧
      target d hd (a+1+n) (v.take i) ≤ target d hd n x + 2^(n+1)*2^(a+1) := by
  have e : x.length ≤ target d hd a (v.take v.length) := by
    rw [List.take_length];exact hx.length_le
  have ex : ∃ i, x.length ≤ target d hd a (v.take i) := ⟨_,e⟩
  let i := Nat.find ex
  have hi : i ≤ v.length := Nat.find_min' ex e
  have ge : x.length ≤ target d hd a (v.take i) := Nat.find_spec ex
  have lt (j : ℕ) (h : j < i) : target d hd a (v.take j) < x.length :=
    Nat.lt_of_not_ge (Nat.find_min ex h)
  have le : target d hd a (v.take i) ≤ x.length + 2^(a+1) := by
    cases eq : i with
    | zero => simp [target,nextWord]
    | succ k =>
      have kg : k < v.length := by omega
      rw [← List.take_append_getElem kg,tgt_add]
      have c : Legal d hd [v[k]] := (language hd).sub hv
        (List.infix_append_right.trans (show v.take k ++ [v[k]] <:+: v by
          rw [List.take_append_getElem kg];exact (List.take_prefix _ _).isInfix))
      have l := target_limit hd c a
      simp at l
      have := lt k (by omega)
      omega
  refine ⟨i,hi,ge,lt,le,?_⟩
  let y := nextWord d hd (a+1) (v.take i)
  have hy : y <+: nextWord d hd (a+1) v := by
    refine ⟨nextWord d hd (a+1) (v.drop i),?_⟩
    simp only [y,nextWord,← List.flatMap_append,List.take_append_drop]
  have pre : x <+: y := by
    rw [List.prefix_iff_eq_take]
    calc
      x = (nextWord d hd (a+1) v).take x.length := List.prefix_iff_eq_take.mp hx
      _ = y.take x.length := by
        rw [List.prefix_iff_eq_take.mp hy,List.take_take,min_eq_left (show x.length ≤ y.length from ge)]
  obtain ⟨z,ez⟩ := pre
  have c : Legal d hd z := (language hd).sub (evolved_legal hd (a+1)
    ((language hd).sub hv (List.take_prefix i v).isInfix))
      (show z <:+: y by rw [← ez];exact List.infix_append_right)
  have len : z.length ≤ 2^(a+1) := by
    change y.length ≤ _ at le
    rw [← ez,List.length_append] at le
    omega
  have t : target d hd (a+1+n) (v.take i) = target d hd n x + target d hd n z := by
    rw [← tgt_add,ez]
    unfold target y
    rw [compose_word,Nat.add_assoc (a+1) n 1]
  have b := (target_limit hd c n).trans (Nat.mul_le_mul_left _ len)
  omega


def Later (d : ℕ) (hd : 2 ≤ d) (a n M : ℕ) (s : Book) :=
  ∀ ⦃w : Tape⦄, Legal d hd w → w.length ≤ M →
    (target d hd a w,target d hd (a+1+n) w) ∈ s

theorem pull_back (hd : 2 ≤ d) (a n : ℕ) {w : Tape} (h : Legal d hd w) :
    ∃ u : Tape, Legal d hd u ∧ u.length ≤ w.length ∧
      w.length ≤ target d hd a u + 2^(a+1) ∧ target d hd a u ≤ w.length + 2^(a+1) ∧
      target d hd n w ≤ target d hd (a+1+n) u + 2^(n+1)*2^(a+1) ∧
      target d hd (a+1+n) u ≤ target d hd n w + 2^(n+1)*2^(a+1) := by
  obtain ⟨k,g⟩ := h
  have t := g.trans (contains_tiles hd k (a+1) k le_rfl (by omega))
  let b := k+(a+1)*d-(a+1)
  have e : k+(a+1)*d = b+(a+1) := by
    have := Nat.mul_le_mul_left (a+1) (show 1 ≤ d by omega)
    unfold b
    omega
  rw [e,← on_tile] at t
  let v := family d hd b
  obtain ⟨x,y,eq⟩ := t
  have hv : Legal d hd v := full hd b
  have hx : x++w <+: nextWord d hd (a+1) v := ⟨y,eq⟩
  obtain ⟨i,il,ig,im,iu,ia,ib⟩ := cut_prefix hd a n hv ((List.prefix_append x w).trans hx)
  obtain ⟨j,jl,jg,jm,ju,ja,jb⟩ := cut_prefix hd a n hv hx
  rw [List.length_append] at jg jm ju
  rw [tgt_add] at ja jb
  have ij : i ≤ j := by
    by_contra! l
    have := im j l
    omega
  have hlen : j-i ≤ w.length := by
    by_contra! h
    have l := jm (i+w.length) (by omega)
    have := tgt_prefix hd a v (show i ≤ i+w.length by omega) (by omega)
    omega
  let u := (v.drop i).take (j-i)
  have q : v.take j = v.take i ++ u := by
    conv_lhs => rw [show j=i+(j-i) by omega,List.take_add]
  refine ⟨u,(language hd).sub hv ((List.take_prefix _ _).isInfix.trans
    (List.drop_suffix _ _).isInfix),by unfold u;rw [List.length_take];omega,?_⟩
  rw [q,tgt_add] at ju jg ja jb
  omega

theorem expand_later (hd : 2 ≤ d) {a n M : ℕ} {s : Book} (c : Later d hd a n M s) :
    ∃ t : Book, Pairs d hd n M t ∧
      t.card ≤ s.card * ((2*2^(a+1)+1)*(2*(2^(n+1)*2^(a+1))+1)) := by
  let A := 2^(a+1)
  let B := 2^(n+1)*2^(a+1)
  let f (p : (ℕ × ℕ) × (ℕ × ℕ)) := (p.1.1+p.2.1-A,p.1.2+p.2.2-B)
  refine ⟨(s ×ˢ (Finset.range (2*A+1) ×ˢ Finset.range (2*B+1))).image f,?_,?_⟩
  · intro w h e
    obtain ⟨u,g,l,x,y,v,t⟩ := pull_back hd a n h
    let i := w.length + A - target d hd a u
    let j := target d hd n w + B - target d hd (a+1+n) u
    apply Finset.mem_image.mpr
    refine ⟨((target d hd a u,target d hd (a+1+n) u),i,j),
      Finset.mem_product.mpr ⟨c g (l.trans e),Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ?_,Finset.mem_range.mpr ?_⟩⟩,?_⟩
    · simp only [i,A];omega
    · simp only [j,B];omega
    · simp only [f,Prod.mk.injEq,i,j,A,B];omega
  · apply Finset.card_image_le.trans
    simp [A,B]


theorem later_rates (hd : 2 ≤ d) (big : 4 ≤ d) (hD : 0 < D) (a n : ℕ) :
    Gap (Later d hd a n) D := by
  obtain ⟨η,C,c,h⟩ := pair_rates hd big hD n
  let K := (2*2^(a+1)+1)*(2*(2^(n+1)*2^(a+1))+1)
  refine ⟨η,C+share D K,c,fun M m s f => ?_⟩
  obtain ⟨t,g,b⟩ := expand_later hd f
  have p := (Nat.succ_pos _).trans_le (pair_floor hd g)
  have e : 0 < s.card*K := p.trans_le b
  have sp : 0 < s.card := Nat.pos_of_mul_pos_right e
  have kp : 0 < K := Nat.pos_of_mul_pos_left e
  have q := mono_share hD p (show t.card ≤ s.card*K from b)
  have u : share D (s.card*K) = share D s.card + share D K := by
    unfold share
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_mul]
  linarith only [h M m t g,q,u]

theorem two_reading_selection (hd : 2 ≤ d) (hD : 0 < D) (a n : ℕ) :
    (∃ v, Stable d hd v) ∧ NearFloor (Later d hd a n) D ↔ d = 3 := by
  constructor
  · rintro ⟨h,f⟩
    have := above_two hd h
    by_contra e
    exact gap_excludes hD (later_rates hd (by omega) hD a n) f
  intro e
  obtain ⟨h,B,b⟩ := (record_minimum hd).mpr e
  refine ⟨h,linear_near hD ⟨B,fun M => ?_⟩⟩
  obtain ⟨s,c,f⟩ := b M
  let z (p : Profile) := (futureCount d hd a p,futureCount d hd (a+1+n) p)
  refine ⟨s.image z,?_,Finset.card_pos.mpr (Finset.image_nonempty.mpr
    (Finset.card_pos.mp ((Nat.succ_pos _).trans_le (length_floor hd f)))),Finset.card_image_le.trans c⟩
  intro w g l
  exact Finset.mem_image.mpr ⟨profile w,f g l,Prod.ext (future_eq hd g a) (future_eq hd g (a+1+n))⟩

end
end PDT.Space
