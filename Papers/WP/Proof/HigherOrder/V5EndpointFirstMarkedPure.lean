import Papers.WP.Proof.HigherOrder.V5EndpointFirstPureCoefficients

noncomputable section
namespace WP.HigherOrder.V5

def actualPureEndpointC (P : PsiTheory) (g p : ℕ) : ℝ :=
  Real.pi*pureC P g (List.replicate p 0 ++ List.replicate (dimension g p) 2)

def pureEndpointFirstCoefficient (p : ℕ) : ℝ :=
  (p:ℝ)*(5-(p:ℝ))/15-4/9

lemma actualPureEndpointC_zero (P : PsiTheory) (g : ℕ) :
    actualPureEndpointC P g 0 = Real.pi*pureC P g (List.replicate (3*g-3) 2) := by
  simp [actualPureEndpointC,dimension]

lemma actualPureEndpointC_step (P : PsiTheory) (g p : ℕ) (hg : 2 ≤ g) :
    actualPureEndpointC P g (p+1) = actualPureEndpointC P g p *
      (1+((4-2*(p:ℝ))/15)/((complexity g p:ℝ)+(2-(p:ℝ))/5)) := by
  have hm : dimension g (p+1) = dimension g p+1 := by unfold dimension; omega
  have hh : (complexity g p:ℝ) = 2*(g:ℝ)+(p:ℝ)-2 := by
    unfold complexity
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hd : (dimension g p:ℝ) = 3*(g:ℝ)+(p:ℝ)-3 := by
    unfold dimension
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hgR : (2:ℝ) ≤ g := by exact_mod_cast hg
  have hden' : (complexity g p:ℝ)+(2-(p:ℝ))/5 ≠ 0 := by rw [hh]; nlinarith
  have hlink : 3*(2*(g:ℝ)-1+(p:ℝ)+(dimension g p:ℝ)) =
      (15/2)*((complexity g p:ℝ)+(2-(p:ℝ))/5) := by rw [hd,hh];ring
  have hnum : 5*((dimension g p:ℝ)+1) =
      (15/2)*((complexity g p:ℝ)+(2-(p:ℝ))/5)+(2-(p:ℝ)) := by rw [hd,hh];ring
  have he : 5*((dimension g p:ℝ)+1)/(3*(2*(g:ℝ)-1+(p:ℝ)+(dimension g p:ℝ))) =
      1+((4-2*(p:ℝ))/15)/((complexity g p:ℝ)+(2-(p:ℝ))/5) := by
    rw [hlink,hnum]
    generalize hq : (complexity g p:ℝ)+(2-(p:ℝ))/5 = q
    have hqn : q ≠ 0 := by rw [←hq];exact hden'
    field_simp [hqn]
    ring
  unfold actualPureEndpointC
  rw [hm,pureC_zeros_twos_step P g p (dimension g p) hg]
  rw [he]
  ring

lemma pure_endpoint_insertion_first_error (g p : ℕ) (hg : 2 ≤ g) :
    let h : ℝ := complexity g p
    let b : ℝ := (4-2*(p:ℝ))/15
    let d : ℝ := (2-(p:ℝ))/5
    |(1+b/(h+d))-(1+b/h)| ≤ (2*|b*d|)/h^2 := by
  dsimp only
  let h : ℝ := complexity g p
  let b : ℝ := (4-2*(p:ℝ))/15
  let d : ℝ := (2-(p:ℝ))/5
  have hhr : h = 2*(g:ℝ)+(p:ℝ)-2 := by
    dsimp [h,complexity]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hgR : (2:ℝ) ≤ g := by exact_mod_cast hg
  have hh : 0 < h := by rw [hhr]; nlinarith [Nat.cast_nonneg (α := ℝ) p]
  have hdh : h/2 ≤ h+d := by dsimp [d];rw [hhr];nlinarith [Nat.cast_nonneg (α := ℝ) p]
  have hhd : 0 < h+d := by linarith
  have he : (1+b/(h+d))-(1+b/h) = -(b*d)/(h*(h+d)) := by field_simp;ring
  change |(1+b/(h+d))-(1+b/h)| ≤ 2*|b*d|/h^2
  rw [he,abs_div,abs_neg,abs_of_pos (mul_pos hh hhd)]
  apply (div_le_div_iff₀ (mul_pos hh hhd) (sq_pos_of_pos hh)).2
  nlinarith [mul_le_mul_of_nonneg_left hdh hh.le,abs_nonneg (b*d)]

lemma pureC_marked_first_correction (P : PsiTheory) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      |actualPureEndpointC P g p-(1+pureEndpointFirstCoefficient p/(complexity g p:ℝ))| ≤
        C/(complexity g p:ℝ)^2 := by
  induction p with
  | zero =>
    obtain ⟨C,hC,G,hG,herr⟩ := pureC_twos_first_correction P
    refine ⟨4*C+8/9,by positivity,G,hG,?_⟩
    intro g hg
    have hg2 : 2 ≤ g := hG.trans hg
    let h : ℝ := complexity g 0
    have hhr : h = 2*(g:ℝ)-2 := by
      dsimp [h,complexity]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hh : 0 < h := by
      rw [hhr]
      have hgr : (2:ℝ) ≤ g := by exact_mod_cast hg2
      linarith
    have hi : |actualPureEndpointC P g 0-(1+(-4/9:ℝ)/(h+2))| ≤ (4*C)/(h+2)^2 := by
      rw [actualPureEndpointC_zero]
      have hgpos : (0:ℝ) < g := by exact_mod_cast (show 0<g by omega)
      convert herr g hg using 1 <;> rw [hhr] <;> field_simp [hgpos.ne'] <;> ring
    have he := Analysis.first_order_shift_error _ 1 (-4/9) h 2 (4/9) (4*C)
      hh (by norm_num) (by norm_num) (by positivity) (by norm_num) hi
    change |actualPureEndpointC P g 0-(1+pureEndpointFirstCoefficient 0/h)| ≤ (4*C+8/9)/h^2
    convert he using 1 <;> norm_num [pureEndpointFirstCoefficient]
  | succ p ih =>
    obtain ⟨C,hC,G,hG,herr⟩ := ih
    let a : ℝ := pureEndpointFirstCoefficient p
    let b : ℝ := (4-2*(p:ℝ))/15
    let d : ℝ := (2-(p:ℝ))/5
    let D : ℝ := 2*|b*d|
    let E : ℝ := (1+|a|+|b|)^2+4*(1+|a|+|b|)*(C+D)+(C+D)^2
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hE : 0 < E := by dsimp [E]; positivity
    refine ⟨4*(E+|pureEndpointFirstCoefficient (p+1)|),by positivity,G,hG,?_⟩
    intro g hg
    have hg2 : 2 ≤ g := hG.trans hg
    let h : ℝ := complexity g p
    have hh : 1 ≤ h := by dsimp [h];exact_mod_cast (show 1 ≤ complexity g p by unfold complexity;omega)
    have he := Analysis.unit_first_order_product a b (actualPureEndpointC P g p)
      (1+b/(h+d)) C D h hC.le hD hh (herr g hg) (pure_endpoint_insertion_first_error g p hg2)
    have he' : |actualPureEndpointC P g (p+1)-(1+pureEndpointFirstCoefficient (p+1)/h)| ≤ E/h^2 := by
      have ha : pureEndpointFirstCoefficient (p+1) = a+b := by
        dsimp [a,b,pureEndpointFirstCoefficient]
        push_cast
        ring
      rw [ha,actualPureEndpointC_step P g p hg2]
      exact he
    have hs := Analysis.reverse_unit_shift_error _ (pureEndpointFirstCoefficient (p+1)) E h hE.le hh he'
    have hc : (complexity g (p+1):ℝ) = h+1 := by
      have hn : complexity g (p+1) = complexity g p+1 := by unfold complexity;omega
      rw [hn,Nat.cast_add,Nat.cast_one]
    rwa [hc]

end WP.HigherOrder.V5
