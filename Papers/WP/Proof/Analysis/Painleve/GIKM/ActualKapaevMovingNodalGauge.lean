import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleLaxGauge
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualEntireLaxFlatness

/-! The original coupled Lax matrices along curves through the moving double turning point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix Filter PainleveKapaevActual PainleveInfinityActual PainleveVerticalActual
open PainlevePhaseInverseActual PainleveSpectralParameter
open scoped Topology Matrix.Norms.Elementwise

/-- These paths use the physical scale `a = b^4` and keep the dimensionless spectral coordinate fixed. -/
def nodalSpectralPath (p b : ℂ) : ℂ := b ^ 4 * p

def nodalDeformationPath (b : ℂ) : ℂ := -6 * b ^ 8

private def nodalGauge (b : ℂ) : Mat2 := !![b, 0; 0, b⁻¹]
private def nodalGaugeInv (b : ℂ) : Mat2 := !![b⁻¹, 0; 0, b]

/-- The exact deformation coefficient from the original two Lax matrices in the moving gauge. -/
def actualMovingNodalCoefficient (k : ℤ) (p b : ℂ) : Mat2 :=
  let lam := nodalSpectralPath p b
  let x := nodalDeformationPath b
  nodalGaugeInv b * ((4 * b ^ 3 * p) • actualLaxA k lam x +
      (-48 * b ^ 7) • actualLaxB k lam x) * nodalGauge b - b⁻¹ • sigma3

/-- The original shift removes powers of the deformation scale from the off-diagonal amplitudes. -/
theorem actualMovingNodalCoefficient_entries (k : ℤ) (p : ℂ) {b : ℂ} (hb : b ≠ 0) :
    let x := nodalDeformationPath b
    let Y := actualKapaevY k x / b ^ 4
    let d := 4 * b ^ 3 * p * deriv (actualKapaevY k) x + b⁻¹
    actualMovingNodalCoefficient k p b =
      !![-d, b ^ 9 * (4 * p * (2 * p ^ 2 + 2 * Y * p - 6 + 2 * Y ^ 2) - 48 * (p + 2 * Y));
        b ^ 9 * (8 * p * (p - Y) - 48), d] := by
  dsimp only [actualMovingNodalCoefficient, nodalSpectralPath, nodalDeformationPath]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nodalGauge, nodalGaugeInv, actualLaxA, actualLaxB, sigma3, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  all_goals field_simp [hb] <;> ring

/-- The dominant coupled deformation matrix is nondegenerate at the double turning point. -/
def movingNodalLeadingCoefficient (p : ℂ) : Mat2 :=
  ((4 / 5 : ℂ) * (p - 3) * (p + 2)) • !![0, p + 2; 1, 0]

theorem movingNodalLeadingCoefficient_eq (p : ℂ) :
    movingNodalLeadingCoefficient p =
      (1 / 10 : ℂ) • !![0, 4 * p * (2 * p ^ 2 + 2 * p - 4) - 48 * (p + 2);
        8 * p * (p - 1) - 48, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [movingNodalLeadingCoefficient, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem movingNodalLeadingCoefficient_det_at_doublePoint :
    (movingNodalLeadingCoefficient 1).det = -(1728 / 25 : ℂ) := by
  norm_num [movingNodalLeadingCoefficient, Matrix.det_fin_two]

/-- The two leading eigendirections agree with the shifted phase on the original root sheet. -/
theorem movingNodalLeadingCoefficient_mulVec {p u : ℂ} (hu : u ^ 2 = p + 2) :
    let G := (4 / 5 : ℂ) * u ^ 5 - 4 * u ^ 3
    movingNodalLeadingCoefficient p *ᵥ ![u, 1] = G • ![u, 1] ∧
      movingNodalLeadingCoefficient p *ᵥ ![-u, 1] = (-G) • ![-u, 1] := by
  have hp : p = u ^ 2 - 2 := eq_sub_of_add_eq hu.symm
  subst p
  constructor <;> ext i <;> fin_cases i <;>
    simp [movingNodalLeadingCoefficient, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma nodalSpectralPath_hasDerivAt (p b : ℂ) :
    HasDerivAt (nodalSpectralPath p) (4 * b ^ 3 * p) b := by
  change HasDerivAt (fun d : ℂ => d ^ 4 * p) (4 * b ^ 3 * p) b
  simpa only [Pi.pow_apply, Nat.cast_ofNat, show (4 : ℕ) - 1 = 3 by decide, id_eq, mul_one]
    using (((hasDerivAt_id b).pow 4).mul_const p)

private lemma nodalDeformationPath_hasDerivAt (b : ℂ) :
    HasDerivAt nodalDeformationPath (-48 * b ^ 7) b := by
  apply (((hasDerivAt_id b).pow 8).const_mul (-6)).congr_deriv
  dsimp only [id_eq]
  norm_num
  ring

/-- The literal normalized frame solves the coupled equation along the physical deformation. -/
theorem actualEntireMatrix_movingNodal_hasDerivAt {k : ℤ} {b : ℂ}
    (hx : nodalDeformationPath b ∈ actualKapaevRegularSet k) (hb : 0 < (b ^ 4).re) (p : ℂ) :
    let x := nodalDeformationPath b
    let lam := nodalSpectralPath p b
    HasDerivAt (fun d => actualEntireMatrix k (nodalDeformationPath d) (nodalSpectralPath p d))
      (((4 * b ^ 3 * p) • actualLaxA k lam x + (-48 * b ^ 7) • actualLaxB k lam x) *
        actualEntireMatrix k x lam) b := by
  let X := nodalDeformationPath
  let Λ := nodalSpectralPath p
  let g (w : ℂ) := branchRoot (-w / 6) * p
  have hgEq : (g ∘ X) =ᶠ[𝓝 b] Λ := by
    have hCont : Continuous (fun d : ℂ => (d ^ 4).re) := continuous_re.comp (continuous_id.pow 4)
    filter_upwards [hCont.continuousAt.eventually_const_lt hb] with d hd
    change branchRoot (-(X d) / 6) * p = d ^ 4 * p
    rw [show -(X d) / 6 = (d ^ 4) ^ 2 by unfold X nodalDeformationPath; ring,
      branchRoot_square_of_re_pos hd]
  have hArg : -(X b) / 6 ∈ slitPlane := by
    rw [show -(X b) / 6 = (b ^ 4) ^ 2 by unfold X nodalDeformationPath; ring]
    exact square_mem_slit_of_re_pos hb
  have hg : AnalyticAt ℂ g (X b) := by
    have hA : AnalyticAt ℂ (fun w : ℂ => -w / 6) (X b) := analyticAt_id.neg.div_const
    exact (hA.cpow analyticAt_const hArg).mul analyticAt_const
  have hXE := nodalDeformationPath_hasDerivAt b
  have hΛ := nodalSpectralPath_hasDerivAt p b
  have hDeriv := ((hg.differentiableAt.hasDerivAt.scomp b hXE).congr_of_eventuallyEq hgEq.symm).unique hΛ
  have hgVal : g (X b) = Λ b := hgEq.eq_of_nhds
  have hF := actualEntireMatrix_path_hasDerivAt hx hg
  rw [actualVerticalCoefficient_parameter_equation hx, sub_self, mul_zero, add_zero] at hF
  have hFG := (hF.scomp b hXE).congr_of_eventuallyEq
    (hgEq.mono fun d hd => congrArg (actualEntireMatrix k (X d)) hd.symm)
  apply hFG.congr_deriv
  have hD : (-48 * b ^ 7) * deriv g (nodalDeformationPath b) = 4 * b ^ 3 * p := hDeriv
  rw [hgVal, smul_add, smul_smul, hD, ← Matrix.smul_mul, ← Matrix.smul_mul, add_mul]

private theorem nodalGauge_mul_inv {b : ℂ} (hb : b ≠ 0) : nodalGauge b * nodalGaugeInv b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nodalGauge, nodalGaugeInv, Matrix.mul_apply, Fin.sum_univ_two, hb]

private theorem nodalGaugeInv_hasDerivAt {b : ℂ} (hb : b ≠ 0) :
    HasDerivAt nodalGaugeInv (-(b⁻¹ • sigma3) * nodalGaugeInv b) b := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [nodalGaugeInv, sigma3, Matrix.mul_apply, Fin.sum_univ_two, inv_pow, pow_two] using
      (hasDerivAt_inv hb)
  · simpa [nodalGaugeInv, sigma3, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const b (0 : ℂ)
  · simpa [nodalGaugeInv, sigma3, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const b (0 : ℂ)
  · have he : (-(b⁻¹ • sigma3) * nodalGaugeInv b) 1 1 = 1 := by
      simp [nodalGaugeInv, sigma3, Matrix.mul_apply, Fin.sum_univ_two, hb]
    change HasDerivAt (fun x : ℂ => x) ((-(b⁻¹ • sigma3) * nodalGaugeInv b) 1 1) b
    rw [he]
    exact hasDerivAt_id' b

/-- The genuine frame in the moving gauge uses the explicit regular leading coefficient. -/
theorem actualGaugedFrame_movingNodal_hasDerivAt {k : ℤ} {b : ℂ}
    (hx : nodalDeformationPath b ∈ actualKapaevRegularSet k) (hb : 0 < (b ^ 4).re) (p : ℂ) :
    let x := nodalDeformationPath b
    let lam := nodalSpectralPath p b
    HasDerivAt (fun d => nodalGaugeInv d *
      actualEntireMatrix k (nodalDeformationPath d) (nodalSpectralPath p d))
      (actualMovingNodalCoefficient k p b * (nodalGaugeInv b * actualEntireMatrix k x lam)) b := by
  have hNZ : b ≠ 0 := by
    intro he
    rw [he] at hb
    norm_num at hb
  apply (mat2_hasDerivAt_mul (nodalGaugeInv_hasDerivAt hNZ)
    (actualEntireMatrix_movingNodal_hasDerivAt hx hb p)).congr_deriv
  unfold actualMovingNodalCoefficient
  simp only [sub_mul, neg_mul, mul_assoc]
  rw [← mul_assoc (nodalGauge b) (nodalGaugeInv b), nodalGauge_mul_inv hNZ, one_mul]
  abel

/-- The projective equation for each actual moving-frame column, in the coupled time variable. -/
theorem actualGaugedFrame_movingNodal_ratio_hasDerivAt {k : ℤ} {b : ℂ}
    (hx : nodalDeformationPath b ∈ actualKapaevRegularSet k) (hb : 0 < (b ^ 4).re) (p : ℂ)
    (j : Fin 2)
    (h₀ : (nodalGaugeInv b * actualEntireMatrix k (nodalDeformationPath b) (nodalSpectralPath p b)) 0 j ≠ 0) :
    let F (d : ℂ) := nodalGaugeInv d *
      actualEntireMatrix k (nodalDeformationPath d) (nodalSpectralPath p d)
    let R (d : ℂ) := F d 1 j / F d 0 j
    let B := actualMovingNodalCoefficient k p b
    HasDerivAt R (B 1 0 + (B 1 1 - B 0 0) * R b - B 0 1 * R b ^ 2) b := by
  let F (d : ℂ) := nodalGaugeInv d *
    actualEntireMatrix k (nodalDeformationPath d) (nodalSpectralPath p d)
  let B := actualMovingNodalCoefficient k p b
  have hD : HasDerivAt F (B * F b) b := actualGaugedFrame_movingNodal_hasDerivAt hx hb p
  have hD₀ := (hasDerivAt_pi.mp (hasDerivAt_pi.mp hD 0) j)
  have hD₁ := (hasDerivAt_pi.mp (hasDerivAt_pi.mp hD 1) j)
  apply (hD₁.div hD₀ h₀).congr_deriv
  change ((B * F b) 1 j * F b 0 j - F b 1 j * (B * F b) 0 j) / (F b 0 j) ^ 2 =
    B 1 0 + (B 1 1 - B 0 0) * (F b 1 j / F b 0 j) - B 0 1 * (F b 1 j / F b 0 j) ^ 2
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp [show F b 0 j ≠ 0 from h₀]
  ring

end WP.Analysis.PainleveKapaevSaddleActual
