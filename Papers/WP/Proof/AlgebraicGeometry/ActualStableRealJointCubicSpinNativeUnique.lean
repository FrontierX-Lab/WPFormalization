import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativeTwist

/-! The twist contractions determine the Levi pairing at each regular point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

namespace Drop.Genus

variable {g n : ℕ} {h : 2 < 2 * g + n}
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel d₀
local notation "J₀" => SmoothCurves.rotation d₀
variable {i : Index (families h)} {x : RealModel (WP.dimension g n)}

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
    {D : ReferencePants G P g}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P 0}

theorem native_levi_eq (N N' : Scalar h 0) (hx : x ∈ smoothOpen h i)
    (hp : Semipositive N i x) (hn : liouville (N.metrics.curvature 0 i x) ≠ 0)
    (F B : ClassicalFNCoordinates D 0)
    (hf : ContDiffAt ℝ 1 (coords F ∘ m) x) (hb : ContDiffAt ℝ 1 (coords B ∘ m) x)
    (he : ∀ v w, N.metrics.curvature 0 i x ![v, w] = cuffPairing F m x v w)
    (he' : ∀ v w, N'.metrics.curvature 0 i x ![v, w] = cuffPairing B m x v w)
    (v w : V) : N.levi i x v w = N'.levi i x v w := by
  let A := (LinearMap.equivOfDetNeZero (fderiv ℝ (coords F ∘ m) x).toLinearMap
    (cuff_rank F hf _ he hn)).toContinuousLinearEquiv
  have ha : HasStrictFDerivAt (coords F ∘ m) A.toContinuousLinearMap x :=
    hf.hasStrictFDerivAt one_ne_zero
  have hu (z : V) (k : Fin d₀) :
      N.levi i x z (A.symm (twist k)) = fderiv ℝ (cuff D k ∘ m) x z := by
    rw [← N.curvature_apply i hx,he]
    exact cuff_twist F (hf.differentiableAt one_ne_zero) (A.apply_symm_apply _) z
  have ht (z : V) (k : Fin d₀) :
      N'.levi i x z (A.symm (twist k)) = fderiv ℝ (cuff D k ∘ m) x z := by
    rw [← N'.curvature_apply i hx,he']
    exact cuff_twist B (hb.differentiableAt one_ne_zero)
      (native_twist_change F B A ha (hb.differentiableAt one_ne_zero) k) z
  let L : V → Module.Dual ℝ V := fun z =>
    leviMap hx (ContinuousLinearMap.id ℝ V) N z - leviMap hx (ContinuousLinearMap.id ℝ V) N' z
  apply sub_eq_zero.mp
  refine rotation_unique hx (native_positive_of_rank N hx hp hn) A ?_ L ?_ ?_ v w
  · intro z k
    rw [hu,cuff_derivative F m k (hf.differentiableAt one_ne_zero),split_length]
    rfl
  · intro z k
    exact sub_eq_zero.mpr ((hu z k).trans (ht z k).symm)
  intro z y
  exact congrArg₂ (· - ·) (N.levi_rotate i hx z y) (N'.levi_rotate i hx z y)

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
