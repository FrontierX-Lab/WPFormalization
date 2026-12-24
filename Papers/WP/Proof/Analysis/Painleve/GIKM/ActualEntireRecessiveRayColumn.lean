import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualRaySpectralEquation

/-! A nonzero entire same-A column, matched to the SAME normalized actual ray fixed point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveRayColumnActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainleveRayActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma mat2_vec_hasDerivAt_complex {F : ℂ → Mat2} {v : ℂ → Vec2}
    {D : Mat2} {w : Vec2} {lam : ℂ} (hF : HasDerivAt F D lam) (hv : HasDerivAt v w lam) :
    HasDerivAt (fun z => F z *ᵥ v z) (D *ᵥ v lam + F lam *ᵥ w) lam := by
  apply hasDerivAt_pi.mpr
  intro i
  have hf a b := hasDerivAt_pi.mp (hasDerivAt_pi.mp hF a) b
  have hvec j := hasDerivAt_pi.mp hv j
  convert! ((hf i 0).mul (hvec 0)).add ((hf i 1).mul (hvec 1)) using 1
  · funext z
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply]
    ring

def rayBasePoint (k : ℤ) (x : ℂ) : ℝ := rayRadius k x + 1

def actualRayCoefficient (k : ℤ) (x : ℂ) : Vec2 :=
  actualSpectralAdj k x (rayBasePoint k x : ℂ) *ᵥ actualSpectralRay k x (rayBasePoint k x)

def actualEntireRayColumn (k : ℤ) (x lam : ℂ) : Vec2 :=
  actualSpectralPsi k x lam *ᵥ actualRayCoefficient k x

lemma actualEntireRayColumn_hasDerivAt (k : ℤ) (x lam : ℂ) :
    HasDerivAt (actualEntireRayColumn k x)
      (actualLaxA k lam x *ᵥ actualEntireRayColumn k x lam) lam := by
  convert! mat2_vec_hasDerivAt_complex (actualSpectralPsi_hasDerivAt k x lam)
    (hasDerivAt_const lam (actualRayCoefficient k x)) using 1
  simp only [actualEntireRayColumn, Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec]

lemma actualEntireRayColumn_entire (k : ℤ) (x : ℂ) :
    AnalyticOnNhd ℂ (actualEntireRayColumn k x) univ := by
  have hd : Differentiable ℂ (actualEntireRayColumn k x) :=
    fun lam => (actualEntireRayColumn_hasDerivAt k x lam).differentiableAt
  exact hd.differentiableOn.analyticOnNhd isOpen_univ

lemma actualEntireRayColumn_zero (k : ℤ) (x : ℂ) :
    actualEntireRayColumn k x 0 = actualRayCoefficient k x := by
  simp only [actualEntireRayColumn, actualSpectralPsi_zero, Matrix.one_mulVec]

def actualAdjRay (k : ℤ) (x : ℂ) (r : ℝ) : Vec2 :=
  actualSpectralAdj k x (r : ℂ) *ᵥ actualSpectralRay k x r

/-- Genuine real derivative of the actual adjugate-times-new-ray product. -/
lemma actualAdjRay_hasDerivAt_zero {k : ℤ} {x : ℂ} {r : ℝ} (hr : rayRadius k x < r) :
    HasDerivAt (actualAdjRay k x) 0 r := by
  have hAdj := mat2_hasDerivAt_comp_ofReal (actualSpectralAdj_hasDerivAt k x (r : ℂ))
  have hRay := actualSpectralRay_hasDerivAt hr
  apply (mat2_vec_hasDerivAt_real hAdj hRay).congr_deriv
  simp only [neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_add_cancel]

lemma actualAdjRay_constant {k : ℤ} {x : ℂ} {r : ℝ} (hr : rayRadius k x < r) :
    actualAdjRay k x r = actualRayCoefficient k x := by
  have hDiff : DifferentiableOn ℝ (actualAdjRay k x) (Ioi (rayRadius k x)) :=
    fun s hs => (actualAdjRay_hasDerivAt_zero hs).differentiableAt.differentiableWithinAt
  have hZero : (Ioi (rayRadius k x)).EqOn (deriv (actualAdjRay k x)) 0 :=
    fun s hs => (actualAdjRay_hasDerivAt_zero hs).deriv
  have hbase : rayRadius k x < rayBasePoint k x := by dsimp [rayBasePoint]; linarith
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (rayRadius k x)).isPreconnected
    hDiff hZero hr hbase

/-- Equality holds on the WHOLE open positive tail, not just at the base point. -/
theorem actualEntireRayColumn_matches {k : ℤ} {x : ℂ} {r : ℝ} (hr : rayRadius k x < r) :
    actualEntireRayColumn k x (r : ℂ) = actualSpectralRay k x r := by
  have hc := actualAdjRay_constant hr
  have hm := congrArg (fun v : Vec2 => actualSpectralPsi k x (r : ℂ) *ᵥ v) hc
  rw [actualAdjRay, Matrix.mulVec_mulVec, actualSpectralPsi_mul_adj, Matrix.one_mulVec] at hm
  exact hm.symm

def normalizedEntireRayColumn (k : ℤ) (x : ℂ) (r : ℝ) : Vec2 :=
  Complex.exp (infinityTheta x r) •
    ((infinityF5Inv k x (r : ℂ) * branchGaugeInv (r : ℂ)) *ᵥ actualEntireRayColumn k x (r : ℂ))

/-- The actual entire column has EXACTLY the original ray fixed-point normalization. -/
lemma normalizedEntireRayColumn_eq {k : ℤ} {x : ℂ} {r : ℝ} (hr : rayRadius k x < r) :
    normalizedEntireRayColumn k x r = actualRayColumn k x r := by
  have hr0 := (rayRadius_pos k x).trans hr
  have hdet := ray_F5_det_ne_zero hr.le
  have hInv : (infinityF5Inv k x (r : ℂ) * branchGaugeInv (r : ℂ)) * actualGF k x (r : ℂ) = 1 := by
    unfold actualGF
    rw [mul_assoc, ← mul_assoc (branchGaugeInv (r : ℂ)),
      (branchGauge_inverse (Complex.ofReal_ne_zero.mpr hr0.ne')).1, one_mul,
      (infinityF5Inv_inverse hdet).1]
  have he : Complex.exp (infinityTheta x r) * Complex.exp (-infinityTheta x r) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [normalizedEntireRayColumn, actualEntireRayColumn_matches hr, actualSpectralRay,
    Matrix.mulVec_smul, smul_smul, he, one_smul, Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]

lemma normalizedEntireRayColumn_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (normalizedEntireRayColumn k x) atTop (𝓝 rayUnit) := by
  apply (actualRayColumn_tendsto k x).congr'
  filter_upwards [eventually_gt_atTop (rayRadius k x)] with r hr
  exact (normalizedEntireRayColumn_eq hr).symm

/-- Nonzero follows from the TRUE e2 infinity limit, not a formal ODE existence assertion. -/
theorem actualRayCoefficient_ne_zero (k : ℤ) (x : ℂ) : actualRayCoefficient k x ≠ 0 := by
  intro hc
  have he : actualRayColumn k x =ᶠ[atTop] fun _ : ℝ => (0 : Vec2) := by
    filter_upwards [eventually_gt_atTop (rayRadius k x)] with r hr
    rw [← normalizedEntireRayColumn_eq hr, normalizedEntireRayColumn, actualEntireRayColumn,
      hc, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]
  have hbad := (actualRayColumn_tendsto k x).congr' he
  have hv : (0 : Vec2) = rayUnit := tendsto_nhds_unique tendsto_const_nhds hbad
  have h1 := congrArg (fun v : Vec2 => v 1) hv
  norm_num [rayUnit] at h1

lemma actualEntireRayColumn_ne_zero (k : ℤ) (x lam : ℂ) : actualEntireRayColumn k x lam ≠ 0 := by
  intro hy
  have hh := congrArg (fun v : Vec2 => actualSpectralAdj k x lam *ᵥ v) hy
  rw [actualEntireRayColumn, Matrix.mulVec_mulVec, actualSpectralAdj_mul_psi,
    Matrix.one_mulVec, Matrix.mulVec_zero] at hh
  exact actualRayCoefficient_ne_zero k x hh

/-- One actual entire same-A column, matched to the SAME normalized fixed point on r>R. -/
theorem exists_actual_entire_recessive_ray_column (k : ℤ) {x : ℂ}
    (_hx : x ∈ actualKapaevRegularSet k) :
    ∃ c : Vec2, c ≠ 0 ∧ ∃ Y : ℂ → Vec2, AnalyticOnNhd ℂ Y univ ∧ Y 0 = c ∧
      (∀ lam : ℂ, HasDerivAt Y (actualLaxA k lam x *ᵥ Y lam) lam) ∧
      (∀ lam : ℂ, Y lam ≠ 0) ∧
      (∀ r : ℝ, rayRadius k x < r → Y (r : ℂ) = actualSpectralRay k x r) ∧
      Tendsto (fun r : ℝ => Complex.exp (infinityTheta x r) •
        ((infinityF5Inv k x (r : ℂ) * branchGaugeInv (r : ℂ)) *ᵥ Y (r : ℂ)))
        atTop (𝓝 rayUnit) := by
  exact ⟨actualRayCoefficient k x, actualRayCoefficient_ne_zero k x, actualEntireRayColumn k x,
    actualEntireRayColumn_entire k x, actualEntireRayColumn_zero k x,
    actualEntireRayColumn_hasDerivAt k x, actualEntireRayColumn_ne_zero k x,
    fun _ hr => actualEntireRayColumn_matches hr, normalizedEntireRayColumn_tendsto k x⟩

end WP.Analysis.PainleveRayColumnActual
