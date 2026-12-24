import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendCommon
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRotationUnique
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCuffPlane
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCuffRigid

/-! A nonzero Liouville density upgrades the semipositive Levi form to a positive form. -/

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

theorem native_positive_of_rank (N : Scalar h 0) (hx : x ∈ smoothOpen h i)
    (hp : Semipositive N i x) (hn : liouville (N.metrics.curvature 0 i x) ≠ 0) :
    N.Positive i x := by
  intro u hu
  by_contra ht
  have he := le_antisymm (not_lt.mp ht) (hp u)
  apply hu
  refine vector_unique _ hn fun v => ?_
  have hz : N.metrics.curvature 0 i x ![0,v] = 0 :=
    (N.metrics.curvature 0 i x).toAlternatingMap.map_coord_zero 0 rfl
  rw [hz,N.curvature_apply i hx]
  by_contra hne
  let c := (N.levi i x v (J₀ v) + 1) / ‖N.levi i x u v‖
  have hd := norm_pos_iff.mpr hne
  have hc : 0 < c := div_pos (by linarith [hp v]) hd
  have he' : c * ‖N.levi i x u v‖ = N.levi i x v (J₀ v) + 1 :=
    div_mul_cancel₀ _ hd.ne'
  have hb := semipositive_diagonal hx hp (c • u) v
  have hs : N.levi i x (c • u) v = c * N.levi i x u v := by
    simpa using levi_scale (N := N) hx u v c 1
  rw [hs,norm_mul,Real.norm_of_nonneg hc.le,he',map_smul,levi_scale hx,he] at hb
  linarith [hp v]

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
