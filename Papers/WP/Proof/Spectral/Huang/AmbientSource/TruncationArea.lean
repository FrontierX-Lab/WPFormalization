import Papers.WP.Proof.Spectral.Huang.AmbientSource.Trace
import Papers.WP.Proof.Spectral.Huang.AmbientSource.GeometricTruncationArea
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The exact retained mass of the original constant mode. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.UniformCusps WP.V5.Stage1.CoherentLift
open Set Function MeasureTheory WP.V5.Spectral.DetectorProof
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

theorem actual_truncation_compl_area (Y : ℝ) (hY : 1 ≤ Y) :
    IsOpen (truncation A B W g n hs X Y)ᶜ ∧
    (A.model g n X).surface.area (truncation A B W g n hs X Y)ᶜ =
      ENNReal.ofReal ((n : ℝ) / Y) :=
  source_cutoff_compl_area A B W g n hs X Y hY

theorem actual_truncation_area (Y : ℝ) (hY : 1 ≤ Y) :
    MeasurableSet (truncation A B W g n hs X Y) ∧
    ((A.model g n X).surface.area (truncation A B W g n hs X Y)).toReal =
      surfaceArea g n - (n : ℝ) / Y :=
  source_cutoff_area A B W g n hs X Y hY

private theorem source_surface_area_pos (hStable : WP.Stable g n) : 0 < surfaceArea g n := by
  have h : (2 : ℝ) < 2 * (g : ℝ) + (n : ℝ) := by exact_mod_cast hStable
  exact mul_pos (by positivity) (by linarith)

private theorem sourceHeight_ge_one (L : ℝ) (Q : ℕ) (hL : 0 ≤ L) :
    1 ≤ truncationHeight L Q := by
  have hE : 1 ≤ Real.exp (L*(Q:ℝ)) := Real.one_le_exp_iff.mpr (by positivity)
  unfold truncationHeight
  linarith

/-- Retained squared (L^2) mass of the very same constant eigenfunction.
This is the coefficient of its compressed rank-one contribution in J.6(v). -/
theorem actual_truncation_normalized_constant_mass (L : ℝ) (Q : ℕ) (hL : 0 ≤ L) :
    sourceRetainedMass A B W g n hs X L Q
      (fun _ => ((Real.sqrt (surfaceArea g n))⁻¹ : ℝ)) =
      1-(n:ℝ)/(surfaceArea g n*truncationHeight L Q) := by
  have hY := sourceHeight_ge_one L Q hL
  obtain ⟨_,hArea⟩ := actual_truncation_area A B W g n hs X (truncationHeight L Q) hY
  have hA := source_surface_area_pos g n hs
  have hConstant : Complex.normSq (((Real.sqrt (surfaceArea g n))⁻¹ : ℝ) : ℂ) =
      (surfaceArea g n)⁻¹ := by
    rw [Complex.normSq_ofReal, ← pow_two, inv_pow, Real.sq_sqrt hA.le]
  unfold sourceRetainedMass
  simp only [hConstant,integral_const,Measure.restrict_apply_univ,Measure.real_def,smul_eq_mul]
  rw [hArea]
  field_simp [hA.ne', (lt_of_lt_of_le zero_lt_one hY).ne']

/-- The actual cutoff of the globally normalized constant on the physical
L² space. The defining indicator uses the common spectral trace cutoff. -/
def truncationConstantVector (L : ℝ) (Q : ℕ) (hL : 0 ≤ L) :
    Lp ℂ 2 (A.model g n X).surface.area :=
  indicatorConstLp 2
    (actual_truncation_area A B W g n hs X _ (sourceHeight_ge_one L Q hL)).1
    (ne_top_of_le_ne_top (A.model g n X).surface.finite_area (measure_mono (subset_univ _)))
    (((Real.sqrt (surfaceArea g n))⁻¹ : ℝ) : ℂ)

theorem truncationConstantVector_norm_sq (L : ℝ) (Q : ℕ) (hL : 0 ≤ L) :
    ‖truncationConstantVector A B W g n hs X L Q hL‖^2 =
      1-(n:ℝ)/(surfaceArea g n*truncationHeight L Q) := by
  let μ := (A.model g n X).surface.area
  let T := truncation A B W g n hs X (truncationHeight L Q)
  have hY := sourceHeight_ge_one L Q hL
  obtain ⟨_,hArea⟩ := actual_truncation_area A B W g n hs X _ hY
  have hA := source_surface_area_pos g n hs
  change ‖indicatorConstLp (μ := μ) (s := T) 2 _ _
    (((Real.sqrt (surfaceArea g n))⁻¹ : ℝ) : ℂ)‖^2 = _
  rw [norm_indicatorConstLp (by norm_num) (by norm_num),mul_pow,
    ENNReal.toReal_ofNat,←Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity),
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_pow,
    Real.sq_sqrt hA.le,Measure.real_def,hArea]
  field_simp [hA.ne', (lt_of_lt_of_le zero_lt_one hY).ne']

/-- For any Hilbert basis the diagonal of the actual compressed constant
projection is absolutely summable, with the paper's exact mass coefficient.
The scalar applies to a polynomial or Borel multiplier evaluated at (a). -/
theorem actual_truncation_constant_projection_trace (L : ℝ) (Q : ℕ) (hL : 0 ≤ L)
    {ι : Type*} (basis : HilbertBasis ι ℂ (Lp ℂ 2 (A.model g n X).surface.area))
    (t : ℝ) :
    let v := truncationConstantVector A B W g n hs X L Q hL
    HasSum (fun i => inner ℂ (basis i)
      ((t : ℂ) • InnerProductSpace.rankOne ℂ v v (basis i)))
      ((t * (1-(n:ℝ)/(surfaceArea g n*truncationHeight L Q)) : ℝ) : ℂ) := by
  dsimp only
  let v := truncationConstantVector A B W g n hs X L Q hL
  have hNorm : inner ℂ v v =
      ((1-(n:ℝ)/(surfaceArea g n*truncationHeight L Q) : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    change (Complex.ofReal ‖v‖)^2 = _
    simpa only [Complex.ofReal_pow] using congrArg Complex.ofReal
      (truncationConstantVector_norm_sq A B W g n hs X L Q hL)
  convert (basis.hasSum_inner_mul_inner v v).mul_left (t : ℂ) using 1
  · funext i
    rw [inner_smul_right,InnerProductSpace.rankOne_apply,inner_smul_right]
  · rw [hNorm,Complex.ofReal_mul]

end WP.V5.AmbientSpectral
