import Papers.WP.Proof.Local.ConformalWitness.ActualCrossing.ActualPrimitiveCrossing
import Papers.WP.Proof.Local.AreaRootedClasses.ReRooting

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.RootedGeodesics

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Spectral.QuotientConjugacyProof

/-- The SAME actual conjugate point equivalence is an isometry for the
original native quotient metrics. No C3 metric specification is an input. -/
def nativeConjugateIsometry (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom = Lambda.val.group) :
    letI := nativeMetric Gamma
    letI := nativeMetric Lambda
    OrbitSurface Gamma ≃ᵢ OrbitSurface Lambda := by
  let := nativeMetric Gamma
  let := nativeMetric Lambda
  refine ⟨conjugatePointEquiv Gamma Lambda C hC, Isometry.of_dist_eq ?_⟩
  intro x y
  exact conjugate_quotientDistance Gamma Lambda C hC x y

/-- Forward point graph on EVERY original upper-half-plane representative. -/
theorem nativeConjugate_projection (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom = Lambda.val.group) (z : ℍ) :
    nativeConjugateIsometry Gamma Lambda C hC (projection Gamma z) =
      projection Lambda (C • z) := rfl

/-- Inverse point graph uses the SAME actual inverse conjugator. -/
theorem nativeConjugate_symm_projection (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom = Lambda.val.group) (z : ℍ) :
    letI := nativeMetric Gamma
    letI := nativeMetric Lambda
    (nativeConjugateIsometry Gamma Lambda C hC).symm (projection Lambda z) =
      projection Gamma (C⁻¹ • z) := rfl

/-- Actual reframing, not a selected replacement rooted surface. -/
def nativeReframe (Gamma : SurfaceGroup) (h : PSL2) :
    letI := nativeMetric Gamma
    letI := nativeMetric (reframedSurface Gamma h)
    OrbitSurface Gamma ≃ᵢ OrbitSurface (reframedSurface Gamma h) :=
  nativeConjugateIsometry Gamma (reframedSurface Gamma h) h⁻¹
    (WP.V5.Local.AreaRootedClasses.reframed_group_map Gamma h)

/-- The original point h.I really becomes the original root of the SAME
reframed subgroup; every other representative also has its exact graph. -/
theorem nativeReframe_projection (Gamma : SurfaceGroup) (h : PSL2) (z : ℍ) :
    nativeReframe Gamma h (projection Gamma z) =
      projection (reframedSurface Gamma h) (h⁻¹ • z) := rfl

theorem nativeReframe_symm_projection (Gamma : SurfaceGroup) (h : PSL2) (z : ℍ) :
    letI := nativeMetric Gamma
    letI := nativeMetric (reframedSurface Gamma h)
    (nativeReframe Gamma h).symm (projection (reframedSurface Gamma h) z) =
      projection Gamma (h • z) := by
  let := nativeMetric Gamma
  let := nativeMetric (reframedSurface Gamma h)
  change projection Gamma ((h⁻¹)⁻¹ • z) = _
  rw [inv_inv]

theorem nativeReframe_root (Gamma : SurfaceGroup) (h : PSL2) :
    nativeReframe Gamma h (projection Gamma (h • UpperHalfPlane.I)) =
      root (reframedSurface Gamma h) := by
  rw [nativeReframe_projection, inv_smul_smul]
  rfl

end WP.V5.Local.ConformalWitness.RootedGeodesics
