import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenCyclicOrbital
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedPinchingClass
import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.DoubleSeries

/-! The original short Euler factor is precisely the original cyclic
Green contribution, with both orientations and all nonzero periods. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.V5.Spectral.ModelZeta WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Spectral.PrimitiveBlocks WP.V5.Spectral.FunnelWordProof
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.SchulzeExact

/-- The actual cylindrical orbital mass is the elementary normalized
short factor for any matrix whose original translation length is the waist. -/
theorem actual_waist_green_orbital_mass
    (s : ℝ≥0) (hs : s ≠ 0) (A : SL(2,ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (hL : translationLength A=(s:ℝ)) (r : ℝ) (hr : 1<r) :
    let _ := cyclic_discreteTopology A hA
    let _ := cyclic_isCancelSMul A hA
    logDeriv (sourceEdgeFactor s) (r:ℂ)/(2*(r:ℂ)-1)=
      2*∑' k : ℕ, ∫ x,cyclicHyperbolicGreenKernel A hA r (k+1) x ∂OrbitSurface.area (Subgroup.zpowers A) := by
  let _ := cyclic_discreteTopology A hA
  let _ := cyclic_isCancelSMul A hA
  have hs₀ : 0<(s:ℝ) := lt_of_le_of_ne s.property (fun h => hs (Subtype.ext h.symm))
  let J (k : ℕ) := ∫ x,cyclicHyperbolicGreenKernel A hA r (k+1) x ∂OrbitSurface.area (Subgroup.zpowers A)
  let F (k : ℕ) : ℂ := (s:ℂ)*Complex.exp (-(r:ℂ)*((k+1:ℕ):ℂ)*(s:ℂ))/
    (1-Complex.exp (-(((k+1:ℕ):ℂ)*(s:ℂ))))
  let d : ℂ := 2*(r:ℂ)-1
  have hd : d≠0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num [d,Complex.mul_re,Complex.sub_re] at he
    linarith
  have hF (k : ℕ) : F k=d*J k := by
    have h := actual_hyperbolic_green_euler_repetition A hA r hr (k+1) (by omega)
    dsimp only at h
    rw [hL] at h
    change (((2*r-1:ℝ):ℂ)*J k)=_ at h
    have hD : ((2*r-1:ℝ):ℂ)=d := by dsimp [d]; push_cast; ring
    rw [hD] at h
    rw [h]
    dsimp [F]
    push_cast
    congr 1
    congr 1
    congr 1
    ring
  change logDeriv (sourceEdgeFactor s) (r:ℂ)/d=2*∑' k : ℕ,J k
  have hEdge : sourceEdgeFactor s=waistFactor (s:ℝ) := by funext z; simp [sourceEdgeFactor,hs]
  rw [hEdge,waist_logDeriv_eq_source_series (s:ℝ) hs₀ _ (zero_lt_one.trans hr)]
  change (2*∑' k : ℕ,F k)/d=2*∑' k : ℕ,J k
  simp_rw [hF]
  rw [tsum_mul_left]
  field_simp [hd]

/-- The physical cyclic contribution of the original chosen marked waist
has exactly the prescribed short Euler logarithmic factor. -/
theorem actual_marked_waist_green_orbital_mass (s : ℝ≥0) (hs : s ≠ 0)
    (r : ℝ) (hr : 1<r) :
    let A := wordMatrix (s:ℝ) (markedUnitBlock true)
    let hA : 2 < |Matrix.trace A.val| := (markedUnitBlock_hyperbolic_iff s true).mpr hs
    let _ := cyclic_discreteTopology A hA
    let _ := cyclic_isCancelSMul A hA
    logDeriv (sourceEdgeFactor s) (r:ℂ)/(2*(r:ℂ)-1)=
      2*∑' k : ℕ, ∫ x,cyclicHyperbolicGreenKernel A hA r (k+1) x ∂OrbitSurface.area (Subgroup.zpowers A) := by
  intro A hA
  have hL : translationLength A=(s:ℝ) := by
    rw [translationLength_eq_arcosh A hA]
    dsimp only [A]
    rw [markedUnitBlock_trace,abs_neg,abs_of_nonneg (by positivity),mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),
      Real.arcosh_cosh (by positivity)]
    ring
  exact actual_waist_green_orbital_mass s hs A hA hL r hr

end WP.V5.Spectral.SchulzeExact
