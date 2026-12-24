import Papers.WP.Proof.Spectral.ActualCuspWeyl.LogProfile
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.MobiusLaplacian
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-! Smoothness of the same compact profile both in its true cusp and on
the rest of the quotient. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Set
open scoped ContDiff UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel HyperbolicMargulis HyperbolicModel.Axial.AxisClassification WP.Analysis
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.MarkedQuotientTransport

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The full projected cusp of the true period-one frame. -/
def actualUnitCuspOpen (P : SL(2, ℝ)) : Set (OrbitSurface Γ) :=
  (fun z : ℍ => OrbitSurface.projection Γ (P • z)) '' {z : ℍ | 1 < z.im}

theorem actualUnitCuspLogProfile_tsupport_in_open
    (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (f : ℝ → ℂ) (hf : HasCompactSupport f) (hSup : tsupport f ⊆ Ioi 0) :
    tsupport (actualUnitCuspLogProfile Γ P f) ⊆ actualUnitCuspOpen Γ P := by
  apply (actualUnitCuspLogProfile_tsupport_subset Γ P γ hγ hFrame f hf).trans
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨horizontalCoordinates.symm a, ?_, rfl⟩
  change 1 < Real.exp a.2
  exact Real.one_lt_exp_iff.mpr (hSup ha.2)

private theorem contDiffAt_logHeightProfile_im {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    {z : ℂ} (hz : 0 < z.im) :
    ContDiffAt ℝ ∞ (fun w : ℂ => logHeightProfile (1 / 2) f w.im) z := by
  have hT : ContDiffAt ℝ ∞ (fun w : ℂ => Real.log w.im) z :=
    Complex.imCLM.contDiff.contDiffAt.log hz.ne'
  exact ((Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul hT))).smul
    (hf.contDiffAt.comp z hT)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem zeroExtendedLift_eventually_zero_of_notMem_tsupport
    (u : OrbitSurface Γ → ℂ) {z : ℂ} (hz : 0 < z.im)
    (hOutside : OrbitSurface.projection Γ ⟨z,hz⟩ ∉ tsupport u) :
    ActualPDE.zeroExtendedLift Γ u =ᶠ[𝓝 z] (fun _ => 0) := by
  have hQ : ContinuousAt (fun q : ℂ => OrbitSurface.projection Γ (UpperHalfPlane.ofComplex q)) z :=
    (OrbitSurface.continuous_projection Γ).continuousAt.comp
      (UpperHalfPlane.contMDiffAt_ofComplex (n := 0) hz).continuousAt
  have hP : OrbitSurface.projection Γ (UpperHalfPlane.ofComplex z) ∈ (tsupport u)ᶜ := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    exact hOutside
  have hNear := hQ.eventually_mem (isClosed_closure.isOpen_compl.mem_nhds hP)
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz, hNear] with q hq hQu
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hq] at hQu
  rw [ActualPDE.zeroExtendedLift, dite_eq_left hq]
  exact notMem_support.mp (fun h => hQu (subset_closure h))

/-- In an actual deck copy of the original cusp, the compact radial
function is literally a smooth composition in the Möbius frame. -/
theorem actualUnitCuspLogProfile_framed_germ
    (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (f : ℝ → ℂ) (a : Γ) {v : ℍ} (hv : 1 < v.im) :
    let T := (a : SL(2, ℝ)) * P
    ActualPDE.zeroExtendedLift Γ (actualUnitCuspLogProfile Γ P f) =ᶠ[𝓝 ((T • v : ℍ) : ℂ)]
      fun z => logHeightProfile (1 / 2) f (mobiusExpression T⁻¹ z).im := by
  intro T
  let q : ℍ := T • v
  have hC : ContinuousAt (fun z : ℂ => (mobiusExpression T⁻¹ z).im) (q : ℂ) :=
    Complex.continuous_im.continuousAt.comp (mobiusExpression_analytic T⁻¹ q).continuousAt
  have hY : 1 < (mobiusExpression T⁻¹ (q : ℂ)).im := by
    rw [mobiusExpression_coe, show T⁻¹ • q = v from inv_smul_smul T v]
    exact hv
  have hNear : ∀ᶠ z in 𝓝 (q : ℂ), 1 < (mobiusExpression T⁻¹ z).im :=
    hC.eventually_mem (isOpen_Ioi.mem_nhds hY)
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds q.im_pos, hNear]
    with z hz hDepth
  let w : ℍ := ⟨z,hz⟩
  let x : ℍ := T⁻¹ • w
  have hW : mobiusExpression T⁻¹ z = (x : ℂ) :=
    mobiusExpression_coe T⁻¹ w
  have hDepth' : 1 < x.im := by rwa [hW] at hDepth
  have heq : a • (P • x) = w := by
    change (a : SL(2, ℝ)) • (P • x) = w
    rw [← mul_smul]
    change T • (T⁻¹ • w) = w
    exact smul_inv_smul T w
  rw [ActualPDE.zeroExtendedLift, dite_eq_left hz, hW]
  change actualUnitCuspLogProfile Γ P f (OrbitSurface.projection Γ w) = _
  rw [← heq, OrbitSurface.projection_smul Γ a]
  exact actualUnitCuspLogProfile_on_horoball Γ P γ hγ hFrame f x hDepth'

/-- The actual compact cusp profile is smooth on the whole original
quotient, read in the precise upstairs differential graph coordinates. -/
theorem contDiffOn_actualUnitCuspLogProfile_zeroExtendedLift
    (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (f : ℝ → ℂ) (hfSmooth : ContDiff ℝ ∞ f) (hf : HasCompactSupport f)
    (hSup : tsupport f ⊆ Ioi 0) :
    ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (actualUnitCuspLogProfile Γ P f))
      UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  let U := actualUnitCuspLogProfile Γ P f
  let p : ℍ := ⟨z,hz⟩
  by_cases hp : OrbitSurface.projection Γ p ∈ actualUnitCuspOpen Γ P
  · obtain ⟨v, hv, hProj⟩ := hp
    obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ (P • v) p).mp hProj
    let T := (a : SL(2, ℝ)) * P
    have hP : T • v = p := by rw [show T = (a : SL(2, ℝ)) * P from rfl, mul_smul]; exact ha
    have hGerm := actualUnitCuspLogProfile_framed_germ Γ P γ hγ hFrame f a hv
    change ActualPDE.zeroExtendedLift Γ U =ᶠ[𝓝 ((T • v : ℍ) : ℂ)]
      fun q => logHeightProfile (1 / 2) f (mobiusExpression T⁻¹ q).im at hGerm
    rw [hP] at hGerm
    have hMob : ContDiffAt ℝ ∞ (mobiusExpression T⁻¹) z :=
      ((mobiusExpression_analytic T⁻¹ p).restrictScalars (𝕜 := ℝ)).contDiffAt
    have hIm : 0 < (mobiusExpression T⁻¹ z).im := by
      rw [show z = (p : ℂ) from rfl, mobiusExpression_coe]
      exact (T⁻¹ • p).im_pos
    have hComp : ContDiffAt ℝ ∞
        (fun q => logHeightProfile (1 / 2) f (mobiusExpression T⁻¹ q).im) z :=
      (contDiffAt_logHeightProfile_im hfSmooth hIm).comp z hMob
    exact (hComp.congr_of_eventuallyEq hGerm).contDiffWithinAt
  · have hOut : OrbitSurface.projection Γ p ∉ tsupport U :=
      fun h => hp (actualUnitCuspLogProfile_tsupport_in_open Γ P γ hγ hFrame f hf hSup h)
    exact (contDiffAt_const.congr_of_eventuallyEq
      (zeroExtendedLift_eventually_zero_of_notMem_tsupport Γ U hz hOut)).contDiffWithinAt

end WP.Geometry.HyperbolicCusps
