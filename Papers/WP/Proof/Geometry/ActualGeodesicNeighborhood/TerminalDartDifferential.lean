import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.OrientedVertexRails
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The terminal square model has strictly signed radial derivative at
each positive original longitudinal parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.GeodesicNeighborhood

/-- The original terminal cap's vertical derivative along its floor. -/
theorem terminalDartCap_hasDerivAt_radial (b : Bool) (s : ℝ) :
    HasDerivAt (fun r => terminalDartCap b s r)
      (2 * ((if b then Real.sqrt s else -Real.sqrt s : ℝ) : ℂ) * Complex.I) 0 := by
  let c : ℂ := ((if b then Real.sqrt s else -Real.sqrt s : ℝ) : ℂ)
  have hCast : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 0 := by
    convert Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := (0 : ℝ)) using 1 <;> rfl
  have hBase : HasDerivAt (fun r : ℝ => c + (r : ℂ) * Complex.I) Complex.I 0 := by
    have h := (hCast.mul_const Complex.I).const_add c
    simpa only [one_mul] using h
  change HasDerivAt (fun r : ℝ => (c + (r : ℂ) * Complex.I)^2) (2*c*Complex.I) 0
  simpa using hBase.fun_pow 2

/-- The full strict differential of the ordinary terminal side has
the same literal signed radial derivative. -/
theorem terminalDartCap_strictDifferential (b : Bool) (s : ℝ) (hs : 0 < s) :
    ∃ L : (ℝ × ℝ) →L[ℝ] ℂ,
      HasStrictFDerivAt (fun p : ℝ × ℝ => terminalDartCap b p.1 p.2) L (s,0) ∧
      L (0,1) = 2 * ((if b then Real.sqrt s else -Real.sqrt s : ℝ) : ℂ) * Complex.I := by
  let f (p : ℝ × ℝ) := terminalDartCap b p.1 p.2
  have hSmooth : ContDiffAt ℝ 1 f (s,0) := terminalDartCap_contDiffAt b s 0 hs
  have hd := (hSmooth.differentiableAt (by norm_num)).hasFDerivAt
  have hf := hSmooth.hasStrictFDerivAt' hd (by norm_num)
  have hLine : HasDerivAt (fun r : ℝ => (s,r)) (0,1) 0 :=
    (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))
  refine ⟨_,hf,?_⟩
  exact (hd.comp_hasDerivAt (0 : ℝ) hLine).unique (terminalDartCap_hasDerivAt_radial b s)

end WP.V5.Stage1.GeodesicNeighborhood
