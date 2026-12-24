import Papers.WP.Proof.Spectral.ActualCuspWeyl.LogProfileSmoothness
import Papers.WP.Proof.Spectral.V5ActualLaplacian
import Mathlib.Analysis.Calculus.Deriv.Support

/-! The original differential graph contains the actual compact log-height profiles. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Set
open scoped ContDiff UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel HyperbolicMargulis HyperbolicModel.Axial.AxisClassification WP.Analysis
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.MarkedQuotientTransport

/-- The actual conjugate of the radial Laplacian on the log-height line. -/
def logCuspProfileLaplacian (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  (1 / 4 : ℝ) • f t - iteratedDeriv 2 f t

theorem tsupport_logCuspProfileLaplacian_subset (f : ℝ → ℂ) :
    tsupport (logCuspProfileLaplacian f) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra h
  have hNear : ∀ᶠ y in 𝓝 x, y ∉ tsupport f := isClosed_closure.isOpen_compl.mem_nhds h
  have hZero : f =ᶠ[𝓝 x] fun _ => 0 :=
    hNear.mono fun _ hn => notMem_support.mp (fun hy => hn (subset_closure hy))
  have hSecond := hZero.deriv.deriv_eq
  have hValue := hZero.self_of_nhds
  have hNo : logCuspProfileLaplacian f x = 0 := by
    unfold logCuspProfileLaplacian
    rw [show 2 = 1 + 1 by decide, iteratedDeriv_succ', iteratedDeriv_one, hSecond, hValue]
    simp
  exact hx hNo

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original positive differential expression maps the compact
profile to the same compactly supported profile of the conjugate. -/
theorem positiveHyperbolicExpression_actualUnitCuspLogProfile
    (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (f : ℝ → ℂ) (hfSmooth : ContDiff ℝ ∞ f) (hf : HasCompactSupport f)
    (hSup : tsupport f ⊆ Ioi 0) (p : ℍ) :
    ActualPDE.positiveHyperbolicExpression Γ (actualUnitCuspLogProfile Γ P f) p =
      actualUnitCuspLogProfile Γ P (logCuspProfileLaplacian f) (OrbitSurface.projection Γ p) := by
  let u := actualUnitCuspLogProfile Γ P f
  let g := logCuspProfileLaplacian f
  let v := actualUnitCuspLogProfile Γ P g
  let F := ActualPDE.zeroExtendedLift Γ u
  have hSupport := tsupport_logCuspProfileLaplacian_subset f
  have hg : HasCompactSupport g := hf.of_isClosed_subset isClosed_closure hSupport
  have hGSup : tsupport g ⊆ Ioi 0 := hSupport.trans hSup
  by_cases hp : OrbitSurface.projection Γ p ∈ actualUnitCuspOpen Γ P
  · obtain ⟨q, hq, hQ⟩ := hp
    obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ (P • q) p).mp hQ
    let T := (a : SL(2, ℝ)) * P
    have hPoint : T • q = p := by change ((a : SL(2, ℝ)) * P) • q = p; rwa [mul_smul]
    have hF : ContDiffAt ℝ 2 F ((T • q : ℍ) : ℂ) := by
      rw [hPoint]
      have hs := contDiffOn_actualUnitCuspLogProfile_zeroExtendedLift Γ P γ hγ hFrame f hfSmooth hf hSup
      exact ((hs _ p.im_pos).contDiffAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds p.im_pos)).of_le (by simp)
    have hLocal : (F ∘ mobiusExpression T) =ᶠ[𝓝 (q : ℂ)]
        fun z : ℂ => logHeightProfile (1 / 2) f z.im := by
      have hOpen : IsOpen {z : ℂ | 1 < z.im} := isOpen_lt continuous_const Complex.continuous_im
      filter_upwards [hOpen.mem_nhds hq] with z hz
      let q' : ℍ := ⟨z, zero_lt_one.trans hz⟩
      change F (mobiusExpression T (q' : ℂ)) = _
      rw [mobiusExpression_coe]
      change ActualPDE.zeroExtendedLift Γ u ((T • q' : ℍ) : ℂ) = _
      rw [ActualPDE.zeroExtendedLift, dite_eq_left (show 0 < ((T • q' : ℍ) : ℂ).im from (T • q').im_pos)]
      change u (OrbitSurface.projection Γ (T • q')) = _
      change u (OrbitSurface.projection Γ (((a : SL(2, ℝ)) * P) • q')) = _
      rw [mul_smul]
      change u (OrbitSurface.projection Γ (a • (P • q'))) = _
      rw [OrbitSurface.projection_smul Γ a]
      exact actualUnitCuspLogProfile_on_horoball Γ P γ hγ hFrame f q' hz
    have hEq := positive_hyperbolic_pullback F T q hF
    rw [(InnerProductSpace.laplacian_congr_nhds hLocal).self_of_nhds, hPoint] at hEq
    have hRad := logHeightProfile_hyperbolic_laplacian (hfSmooth.of_le (by simp))
      (q : ℂ) q.im_pos
    rw [Complex.real_smul, Complex.ofReal_neg] at hRad
    change -((q.im ^ 2 : ℝ) : ℂ) *
      Laplacian.laplacian (fun z : ℂ => logHeightProfile (1 / 2) f z.im) (q : ℂ) =
        logHeightProfile (1 / 2) g q.im at hRad
    change -((p.im ^ 2 : ℝ) : ℂ) * Laplacian.laplacian F (p : ℂ) = v (OrbitSurface.projection Γ p)
    rw [← hEq, hRad, ← hQ]
    exact (actualUnitCuspLogProfile_on_horoball Γ P γ hγ hFrame g q hq).symm
  · have hUOut : OrbitSurface.projection Γ p ∉ tsupport u :=
      fun hu => hp (actualUnitCuspLogProfile_tsupport_in_open Γ P γ hγ hFrame f hf hSup hu)
    have hVOut : OrbitSurface.projection Γ p ∉ tsupport v :=
      fun hv => hp (actualUnitCuspLogProfile_tsupport_in_open Γ P γ hγ hFrame g hg hGSup hv)
    have he := zeroExtendedLift_eventually_zero_of_notMem_tsupport Γ u p.im_pos hUOut
    change -((p.im ^ 2 : ℝ) : ℂ) * Laplacian.laplacian F (p : ℂ) = v (OrbitSurface.projection Γ p)
    rw [(InnerProductSpace.laplacian_congr_nhds he).self_of_nhds, InnerProductSpace.laplacian_const]
    simp only [Pi.zero_apply, mul_zero]
    exact (notMem_support.mp (fun h => hVOut (subset_closure h))).symm


variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- Compact logarithmic profiles are actually square integrable in the
original quotient area. -/
theorem memLp_actualUnitCuspLogProfile
    (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (f : ℝ → ℂ) (hfCont : Continuous f) (hf : HasCompactSupport f) :
    MemLp (actualUnitCuspLogProfile Γ P f) 2 (ActualPDE.surfaceArea Γ) := by
  let g (t : ℝ) := Real.exp (t / 2) • f t
  have hg : Continuous g :=
    (Real.continuous_exp.comp (continuous_id.div_const 2)).smul hfCont
  obtain ⟨M, hM⟩ := (show IsCompact (tsupport f) from hf).exists_bound_of_continuousOn hg.continuousOn
  have hMeas := measurable_actualUnitCuspLogProfile Γ P γ hγ hFrame f hfCont.measurable
  refine MemLp.of_bound hMeas.aestronglyMeasurable (max M 0) (Eventually.of_forall fun q => ?_)
  by_cases hq : q ∈ range (unitCuspPeriodProjection Γ P)
  · obtain ⟨z, rfl⟩ := hq
    rw [actualUnitCuspLogProfile_on_period Γ P γ hγ hFrame]
    let t := Real.log (z : ℍ).im
    have hEq : logHeightProfile (1 / 2) f (z : ℍ).im = g t := by
      change Real.exp ((1 / 2 : ℝ) * t) • f t = Real.exp (t / 2) • f t
      rw [show (1 / 2 : ℝ) * t = t / 2 by ring]
    rw [hEq]
    by_cases ht : t ∈ tsupport f
    · exact le_max_of_le_left (hM t ht)
    · have hF : f t = 0 := notMem_support.mp (fun h => ht (subset_closure h))
      rw [show g t = Real.exp (t / 2) • f t from rfl, hF, smul_zero, norm_zero]
      exact le_max_right _ _
  · rw [actualUnitCuspLogProfile, Function.extend_apply' _ _ q hq, Pi.zero_apply, norm_zero]
    exact le_max_right _ _

/-- The actual compact test and its exact conjugated expression form a
pair in the original compact core. -/
theorem actualUnitCuspLogProfile_mem_compactCorePairs
    (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (f : ℝ → ℂ) (hfSmooth : ContDiff ℝ ∞ f) (hf : HasCompactSupport f)
    (hSup : tsupport f ⊆ Ioi 0) :
    ∃ hu : MemLp (actualUnitCuspLogProfile Γ P f) 2 (ActualPDE.surfaceArea Γ),
    ∃ hv : MemLp (actualUnitCuspLogProfile Γ P (logCuspProfileLaplacian f)) 2
        (ActualPDE.surfaceArea Γ),
      (hu.toLp _, hv.toLp _) ∈ ActualOperator.compactCorePairs Γ := by
  let u := actualUnitCuspLogProfile Γ P f
  let g := logCuspProfileLaplacian f
  let v := actualUnitCuspLogProfile Γ P g
  have huL : MemLp u 2 (ActualPDE.surfaceArea Γ) :=
    memLp_actualUnitCuspLogProfile Γ P γ hγ hFrame f hfSmooth.continuous hf
  have hSupp : HasCompactSupport g :=
    hf.of_isClosed_subset isClosed_closure (tsupport_logCuspProfileLaplacian_subset f)
  have h3 : ContDiff ℝ 3 f := hfSmooth.of_le (by simp)
  have h2 : ContDiff ℝ 2 (deriv f) := h3.deriv'
  have h1 : ContDiff ℝ 1 (deriv (deriv f)) := h2.deriv'
  have hgCont : Continuous g := by
    unfold g logCuspProfileLaplacian
    have he : iteratedDeriv 2 f = deriv (deriv f) := by
      rw [show 2 = 1 + 1 by decide, iteratedDeriv_succ', iteratedDeriv_one]
    simp_rw [he]
    have hQuarter : Continuous (fun t => (1 / 4 : ℝ) • f t) :=
      hfSmooth.continuous.const_smul (1 / 4 : ℝ)
    exact hQuarter.sub h1.continuous
  have hv : MemLp v 2 (ActualPDE.surfaceArea Γ) :=
    memLp_actualUnitCuspLogProfile Γ P γ hγ hFrame g hgCont hSupp
  have hu : ActualPDE.IsSmoothSquareIntegrable Γ u :=
    ⟨contDiffOn_actualUnitCuspLogProfile_zeroExtendedLift Γ P γ hγ hFrame f hfSmooth hf hSup, huL⟩
  refine ⟨huL, hv, u, v, hu, hv, ?_, ?_, rfl, rfl⟩
  · exact hasCompactSupport_actualUnitCuspLogProfile Γ P γ hγ hFrame f hf
  · exact positiveHyperbolicExpression_actualUnitCuspLogProfile Γ P γ hγ hFrame f hfSmooth hf hSup

end WP.Geometry.HyperbolicCusps
