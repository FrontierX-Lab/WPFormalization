import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceGerm

/-! An orientation-preserving lift cannot also have a positive reflected germ. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicModel WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
open WP.Topology WP.Topology.StandardOrientable WP.Geometry.HyperbolicModel.CompleteFiniteType
open Surface.Capping

open WP.Topology.RelativeHomeomorphGerm WP.Topology.PlanarDiskCollarGerm
open WP.Topology.CanonicalOrientableBoundary LeanEval.Topology.ClassificationOfSurfaces
open scoped ComplexConjugate


open WP.CircleLift Surface.Sphere.Monodromy WP.Geometry.HyperbolicCusps Mirror
open scoped unitInterval

theorem vertical_exclusion (A : ℍ ≃ₜ ℍ) (ha : IsotopicToIdentity A)
    (hb : IsotopicToIdentity (vertical.trans A)) : False := by
  let E := (Complex.equivRealProdCLM.toHomeomorph.trans
    (Homeomorph.prodComm ℝ ℝ)).trans horizontalCoordinates.symm
  have hv (z : ℂ) : vertical (E z) = E (conj z) := by
    apply UpperHalfPlane.ext
    rw [vertical_val]
    apply Complex.ext
    · change (-conj (Complex.mk z.im (Real.exp z.re))).re = (conj z).im
      simp
    change (-conj (Complex.mk z.im (Real.exp z.re))).im = Real.exp (conj z).re
    simp
  obtain ⟨Y, hy₀, hy₁, _, hy⟩ := ha
  obtain ⟨Z, hz₀, hz₁, hz, _⟩ := hb
  let H (t : I) := (Z t).trans (Y t).symm
  have hc : Continuous (fun p : I × ℍ => H p.1 p.2) := hy.comp (continuous_fst.prodMk hz)
  have h₀ (z) : H 0 (E z) = E z := by
    change (Y ⟨0, _⟩).symm (Z ⟨0, _⟩ (E z)) = E z
    rw [hy₀, hz₀]
    rfl
  have h₁ (z) : H 1 (E z) = E (conj z) := by
    change (Y ⟨1, _⟩).symm (Z ⟨1, _⟩ (E z)) = E (conj z)
    rw [hy₁, hz₁, Homeomorph.trans_apply, A.symm_apply_apply, hv]
  let F (p : I × Circle) :=
    E.symm (H p.1 (E p.2)) - E.symm (H p.1 (E 0))
  have hf : Continuous F :=
    (E.symm.continuous.comp (hc.comp (continuous_fst.prodMk
      (E.continuous.comp (continuous_subtype_val.comp continuous_snd))))).sub
      (E.symm.continuous.comp (hc.comp (continuous_fst.prodMk continuous_const)))
  have hn (p : I × Circle) : F p ≠ 0 :=
    sub_ne_zero.mpr fun h => p.2.coe_ne_zero (E.injective
      ((H p.1).injective (E.symm.injective h)))
  have he : (1 : ℤ) = -1 := by
    refine turn_id.symm.trans (Eq.trans ?_ turn_conj)
    apply turn_homotopy F hf hn
    · intro z
      simp [F, h₀]
    intro z
    simp only [F, h₁, E.symm_apply_apply]
    simp
  norm_num at he


end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
