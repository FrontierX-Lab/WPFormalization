import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicPoincareRectangleStokes
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalAnnulusPrimitive
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothOriginalAnnulusLift
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Stokes on the actual smooth lifted annulus with its original
endpoint traces, orientation and deck seam. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Function MeasureTheory Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain WP.V5.Stage1.FermiCollar
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

private theorem differentiable_original_curvePoint_re (tr : StraighteningTrace) (c : LiftedCurve) :
    Differentiable ℝ (fun s => (tr.curvePoint c s).re) := by
  cases tr with
  | axial _ ell _ _ =>
    change Differentiable ℝ (fun s => (fermiPlane ell (c.radial s,c.longitudinal s)).1)
    exact ((differentiable_fermiPlane ell).comp
      ((c.radial_smooth.differentiable one_ne_zero).prodMk (c.longitudinal_smooth.differentiable one_ne_zero))).fst
  | cusp _ _ _ | contractible _ _ _ _ _ => exact c.longitudinal_smooth.differentiable one_ne_zero

private theorem vertical_trace_derivative (x : ℝ × ℝ → ℝ) (hx : Differentiable ℝ x) (a s : ℝ) :
    HasDerivAt (fun u => x (a,u)) (fderiv ℝ x (a,s) (0,1)) s := by
  simpa only [Function.comp_def,id_eq] using
    (hx (a,s)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s a).prodMk (hasDerivAt_id s))

private theorem endpoint_integral_of_smooth_annulus (L : ℝ × ℝ → ℍ)
    (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ))) (a : ℝ) (q : ℝ → ℍ)
    (hq : Differentiable ℝ (fun s => (q s).re))
    (he : ∀ s ∈ Icc (0 : ℝ) 1, L (a,s) = q s) :
    (∫ s in (0 : ℝ)..1, fderiv ℝ (fun w => (L w).re) (a,s) (0,1) / (L (a,s)).im) =
      (∫ s in (0 : ℝ)..1, deriv (fun t => (q t).re) s / (q s).im) := by
  have hx : Differentiable ℝ (fun w => (L w).re) :=
    (Complex.reCLM.contDiff.comp hL).differentiable (by simp)
  have hSame : EqOn (fun s => (L (a,s)).re) (fun s => (q s).re) (Icc (0 : ℝ) 1) :=
    fun s hs => congrArg UpperHalfPlane.re (he s hs)
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hs
  have hUnique := uniqueDiffOn_Icc_zero_one s hs'
  have hDeriv : fderiv ℝ (fun w => (L w).re) (a,s) (0,1) = deriv (fun t => (q t).re) s := by
    calc
      _ = derivWithin (fun t => (L (a,t)).re) (Icc (0 : ℝ) 1) s :=
        ((vertical_trace_derivative (fun p => (L p).re) hx a s).hasDerivWithinAt.derivWithin hUnique).symm
      _ = derivWithin (fun t => (q t).re) (Icc (0 : ℝ) 1) s := derivWithin_congr hSame (hSame hs')
      _ = _ := (hq s).hasDerivAt.hasDerivWithinAt.derivWithin hUnique
  change fderiv ℝ (fun w => (L w).re) (a,s) (0,1) / (L (a,s)).im = _
  rw [hDeriv,he s hs']

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
  {n : ℕ} {f : Fin n → ClosedLoop (Space Γ C)} {motion : ℕ → CompactCutIsotopy Γ C}

/-- The actual coherent annulus admits a smooth normalized parametrization.
Its integrated physical oriented Poincaré area is exactly the original
spectral endpoint sweep, with the same original lift and curve parameter. -/
theorem StraighteningAnnulus.exists_actual_poincare_area_sweep
    (A : StraighteningAnnulus f motion) (k : ℕ) (i : Fin n) (hs : smoothClosedLoop Γ C (f i)) :
    ∃ L : C(ℝ × ℝ,ℍ), ContDiff ℝ ∞ (fun p => (L p : ℂ)) ∧
      (∀ t s : unitInterval, L (t.val,s.val) = (A.frame i)⁻¹ • A.lift k i (t,s)) ∧
      (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        poincareAreaPair (L (t,s))
          (fderiv ℝ (fun w => (L w).re) (t,s) (1,0), fderiv ℝ (fun w => (L w).im) (t,s) (1,0))
          (fderiv ℝ (fun w => (L w).re) (t,s) (0,1), fderiv ℝ (fun w => (L w).im) (t,s) (0,1))) =
        A.endpointSweep k i := by
  obtain ⟨L,hL,hSquare,a,b,ha,hSeam⟩ := A.exists_smooth_normalized_original_lift k i hs
  refine ⟨L,hL,hSquare,?_⟩
  have hx : ContDiff ℝ 2 (fun w => (L w).re) := (Complex.reCLM.contDiff.comp hL).of_le (by simp)
  have hy : ContDiff ℝ 2 (fun w => (L w).im) := (Complex.imCLM.contDiff.comp hL).of_le (by simp)
  have hStokes := poincare_rectangle_stokes_of_affine_seam _ _ hx hy (fun p => (L p).im_pos) a b ha
    (fun t => (hSeam t).1) (fun t => (hSeam t).2)
  let tr := A.trace i
  let c := A.terminal k i
  have hAtZero : ∀ s ∈ Icc (0 : ℝ) 1, L (0,s) = tr.initialPoint s := by
    intro s hs
    have h := hSquare 0 ⟨s,hs⟩
    rw [A.start,inv_smul_smul] at h
    exact h
  have hAtOne : ∀ s ∈ Icc (0 : ℝ) 1, L (1,s) = tr.curvePoint c s := by
    intro s hs
    have h := hSquare 1 ⟨s,hs⟩
    rw [A.finish,inv_smul_smul] at h
    exact h
  have hBottom := endpoint_integral_of_smooth_annulus L hL 0 tr.initialPoint
    (differentiable_original_curvePoint_re tr tr.initialCurve) hAtZero
  have hTop := endpoint_integral_of_smooth_annulus L hL 1 (tr.curvePoint c)
    (differentiable_original_curvePoint_re tr c) hAtOne
  rw [hTop,hBottom] at hStokes
  exact hStokes.trans (A.original_endpointSweep_eq_poincare_primitives k i).symm

end WP.Spectral.RelativeGeodesic
