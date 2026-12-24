import Papers.WP.Proof.Spectral.Huang.WeakKernelBase
import Papers.WP.Proof.Spectral.Huang.AmbientSource.ActualHuangPolynomial
import Papers.WP.Proof.Spectral.Huang.AmbientSource.CompactTruncation

/-! The original source-level Abel kernel transported from its native coherent lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

open MeasureTheory Set
open scoped CStarAlgebra InnerProductSpace MatrixGroups UpperHalfPlane
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving
open WP.V5.Spectral WP.V5.Spectral.ActualMeanCorrection WP.V5.Spectral.DetectorProof
open WP.V5.Spectral.HuangContinuous

namespace WP.V5.AmbientSpectral

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "S" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "C" => ClassicalWPTypeSource.sourceCusps (ClassicalWPSource.typeData W g n hs) X
local notation "E" => Lp ℂ 2 (QuotientSurface.area S)

/-- The original quotient kernel on the exact source points, using the
area isometry of the same coherent lift already used by the multiplier. -/
def originalSourceAbelKernel (f : ℝ → ℝ) (x y : (S).Point) : ℝ := by
  let := (C).discrete
  let := (C).free
  let e := sourceIsometry S (hc g n X) (C).lift
  exact orbitAbelKernel (C).lift.group f (e.symm x) (e.symm y)

theorem originalSourceAbelKernel_diagonal (f : ℝ → ℝ) (x : (S).Point) :
    originalSourceAbelKernel A B W g n hs X f x x = diagonalKernel S f x := by
  let := (C).discrete
  let := (C).free
  obtain ⟨z, _, rfl⟩ := (S).surjective_on_domain x
  let e := sourceIsometry S (hc g n X) (C).lift
  let q := WP.Geometry.HyperbolicModel.OrbitSurface.projection (C).lift.group z
  have hProj : e q = (S).project z := sourceIsometry_projection S (hc g n X) (C).lift z
  change orbitAbelKernel (C).lift.group f (e.symm ((S).project z)) (e.symm ((S).project z)) = _
  rw [← hProj, e.symm_apply_apply]
  exact (diagonalKernel_eq_native_periodization S (hc g n X) (C).lift f z).symm

theorem originalSourceAbelKernel_continuous (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hEven : Function.Even f) {T : ℝ}
    (hT : 0 ≤ T) (hf : ∀ t > T, f t = 0) :
    Continuous (fun p : (S).Point × (S).Point =>
      originalSourceAbelKernel A B W g n hs X f p.1 p.2) := by
  let := (C).discrete
  let := (C).free
  let e := sourceIsometry S (hc g n X) (C).lift
  exact (continuous_orbitAbelKernel (C).lift.group f hSmooth hEven T hT hf).comp
    ((e.symm.continuous.comp continuous_fst).prodMk (e.symm.continuous.comp continuous_snd))

/-- Under the original source Hilbert isometry, the matrix coefficients of
the exact physical polynomial are those of its original Abel kernel. -/
theorem actualHuangPolynomial_inner_eq_sourceAbelKernel (hn : 1 ≤ n)
    (b : HuangBump) (p : Polynomial ℝ) (u v : (S).Point → ℂ)
    (hu : Continuous u) (hv : Continuous v) (M N : ℝ)
    (hMu : ∀ q, ‖u q‖ ≤ M) (hNv : ∀ q, ‖v q‖ ≤ N)
    (hU : MemLp u 2 (S).area) (hV : MemLp v 2 (S).area) :
    let f := huangPolynomialTest b (Polynomial.X * p)
    inner ℂ (hV.toLp v) (actualHuangPolynomial A B W g n hs X hn b p (hU.toLp u)) =
      ∫ q, inner ℂ (v q)
        (∫ q',
          (originalSourceAbelKernel A B W g n hs X f q q' : ℂ) * u q' ∂(S).area) ∂(S).area := by
  intro f
  let := (C).discrete
  let := (C).free
  let : IsFiniteMeasure (ActualPDE.surfaceArea (C).lift.group) :=
    ⟨lt_top_iff_ne_top.mpr (source_lift_finite_area S (hc g n X) (C).lift)⟩
  let e := sourceIsometry S (hc g n X) (C).lift
  let U := sourceNativeL2Equiv S (hc g n X) (C).lift
  let hG := ActualOperator.closedDifferentialGraph_singleValued (C).lift.group
  have hCount : (C).atlas.count = n := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr (C).labels).symm
  have hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface (C).lift.group)) :=
    Cusps.actual_noncompact_of_positive_cusp_atlas (C).lift.group (C).atlas (by omega)
  have he : MeasurePreserving e (ActualPDE.surfaceArea (C).lift.group) (S).area :=
    sourceIsometry_area S (hc g n X) (C).lift
  let hU' := hU.comp_measurePreserving he
  let hV' := hV.comp_measurePreserving he
  let M₀ := nativeHuangMultiplier (C).lift.group hG hNC (traceMovingMultiplier b)
  let T₀ := Polynomial.aeval M₀ (Polynomial.X * p)
  have hPoly : actualHuangPolynomial A B W g n hs X hn b p = U.conjStarAlgEquiv T₀ := by
    rw [actualHuangPolynomial, actualHuangBumpOperator, actualHuangContinuousOperator_native_cfc]
    change Polynomial.aeval ((U.conjStarAlgEquiv.toAlgEquiv.restrictScalars ℝ) M₀)
      (Polynomial.X * p) = (U.conjStarAlgEquiv.toAlgEquiv.restrictScalars ℝ) T₀
    exact Polynomial.aeval_algHom_apply (U.conjStarAlgEquiv.toAlgEquiv.restrictScalars ℝ) M₀ _
  have hUpU : U (hU'.toLp (u ∘ e)) = hU.toLp u :=
    sourceNativeL2Equiv_comp_toLp S (hc g n X) (C).lift u hU
  have hUpV : U (hV'.toLp (v ∘ e)) = hV.toLp v :=
    sourceNativeL2Equiv_comp_toLp S (hc g n X) (C).lift v hV
  have hKernel := originalNativeHuangPolynomial_inner_eq_full_Abel_kernel
    (B.group g n hs X) (C).lift hG hNC b p (u ∘ e) (v ∘ e)
    (hu.comp e.continuous) (hv.comp e.continuous) M N
    (fun q => hMu (e q)) (fun q => hNv (e q)) hU' hV'
  have hRow (q : ActualPDE.Surface (C).lift.group) :
      (∫ q' : ActualPDE.Surface (C).lift.group,
        (orbitAbelKernel (C).lift.group f q q' : ℂ) * (u ∘ e) q'
        ∂ActualPDE.surfaceArea (C).lift.group) =
      ∫ q' : (S).Point,
        (originalSourceAbelKernel A B W g n hs X f (e q) q' : ℂ) * u q' ∂(S).area := by
    have h := he.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun q' : (S).Point => (originalSourceAbelKernel A B W g n hs X f (e q) q' : ℂ) * u q')
    convert h using 1
    apply integral_congr_ae
    refine Filter.Eventually.of_forall (fun q' => ?_)
    change (orbitAbelKernel (C).lift.group f q q' : ℂ) * u (e q') =
      (orbitAbelKernel (C).lift.group f (e.symm (e q)) (e.symm (e q')) : ℂ) * u (e q')
    rw [e.symm_apply_apply, e.symm_apply_apply]
  calc
    _ = inner ℂ (hV'.toLp (v ∘ e)) (T₀ (hU'.toLp (u ∘ e))) := by
      rw [← hUpU, ← hUpV, hPoly]
      change inner ℂ (U (hV'.toLp (v ∘ e)))
        (U (T₀ (U.symm (U (hU'.toLp (u ∘ e)))))) = _
      rw [U.symm_apply_apply, U.inner_map_map]
    _ = ∫ q : ActualPDE.Surface (C).lift.group,
      inner ℂ (v (e q))
        (∫ q' : ActualPDE.Surface (C).lift.group,
          (orbitAbelKernel (C).lift.group f q q' : ℂ) * (u ∘ e) q'
          ∂ActualPDE.surfaceArea (C).lift.group) ∂ActualPDE.surfaceArea (C).lift.group := hKernel
    _ = _ := by
      simp_rw [hRow]
      exact he.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun q : (S).Point => inner ℂ (v q)
          (∫ q', (originalSourceAbelKernel A B W g n hs X f q q' : ℂ) * u q' ∂(S).area))

/-- The geometric scalar in `hFull` is the diagonal of this exact kernel
on the original `χ`, including the unremoved constant mode. -/
theorem originalSourceAbelKernel_cutoff_diagonal (b : HuangBump) (p : Polynomial ℝ)
    (L : ℝ) (Q : ℕ) :
    (∫ q in truncation A B W g n hs X (truncationHeight L Q),
      originalSourceAbelKernel A B W g n hs X
        (huangPolynomialTest b (Polynomial.X * p)) q q ∂(S).area) =
      actualTrace A B W g n hs X b Q p L := by
  simp only [originalSourceAbelKernel_diagonal, actualTrace, geometricCutoffTrace, truncation]

end WP.V5.AmbientSpectral
