import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalResolvent

/-! McShane summation on genuine exposed walls and paired oriented gaps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods

variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x)
open WP.Geometry.HyperbolicModel.Axial.Classification WP.V5.GenuineChildCut
open scoped ENNReal
namespace Resolution

variable {hG o ho i} {y : BoundaryWall U → ℝ} (D : Resolution hG o ho i x y)

abbrev Interior := residual hG o ho i D.R

def widthOf (j : exits hG o ho i x) :=
  traceLength (slide (peripheral (D.P j) (y j.val.val.val)) (-x))

def pairOf (j : D.Interior) := (traceLength (D.B j), traceLength (slide (D.B j) (-x)))

def outside (j : exits hG o ho i x) : ℝ≥0∞ :=
  ENNReal.ofReal (fourMarkedBoundaryGap x (y j.val.val.val) (D.widthOf j))

def inside (j : D.Interior) : ℝ≥0∞ :=
  ENNReal.ofReal (fourMarkedBoundaryGap x 0 ((D.pairOf j).1 + (D.pairOf j).2))

include hc hv hb hx in
theorem sum (h : ∀ᵐ s : ℝ, ∃! j, s ∈ gap hG o ho i j) :
    (∑' j, D.outside j) + (2 : ℝ≥0∞)⁻¹ * (∑' j, D.inside j) = ENNReal.ofReal x := by
  let f (j : representatives hG o ho i x) := volume (gap hG o ho i j.val)
  refine Eq.trans ?_ ((group_triples _ D.injective f).trans
    (active_sum hG o ho i hc hv hb hx h))
  rw [← ENNReal.tsum_mul_left]
  congr 1
  · exact tsum_congr fun j => (D.width j).symm
  apply tsum_congr
  intro j
  rw [show f j.val = reading hG o ho i j.val from
    (reading_eq hG o ho i hc hv hb hx j.val).symm,
    reading_generator hG o ho i hc hv hb hx (D.internal j)]
  unfold inside pairOf
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
    div_eq_mul_inv, mul_comm]

end Resolution

end WP.Geometry.HyperbolicGaps.Normal
