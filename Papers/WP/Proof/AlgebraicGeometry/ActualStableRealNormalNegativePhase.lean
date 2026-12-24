import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalReturnCarrier

/-! Read the original negative generator in the inward cuff frame. -/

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
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection G
local notation "P" => wallFrame U o ho i
local notation "R" => ray o ho i

open WP.Geometry.HyperbolicModel.Axial.Classification

def backCuff (s t : ℝ) := R (s-t) 0

theorem back_frame (s t : ℝ) :
    backCuff o ho i s t = conjugateAxis (P * quarterTurn) (-s+t) := by
  rw [backCuff,ray_zero,conjugateAxis,conjugateAxis,mul_smul,quarterTurn_axis]
  congr 2
  ring

theorem back_isometry (s : ℝ) : Isometry (backCuff o ho i s) := by
  apply Isometry.of_dist_eq
  intro u v
  rw [back_frame,back_frame,(isometry_conjugateAxis _).dist_eq,dist_add_left]

omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
theorem back_shift {a : G} (ha : same (matrix o ho i a) (diagonal (-x))) (s t : ℝ) :
    backCuff o ho i s (t+x) = a • backCuff o ho i s t := by
  rw [backCuff,backCuff,ray_shift o ho i ha]
  congr 1
  ring

include hG hb hx in
omit [DiscreteTopology G] in
theorem back_injective (s : ℝ) :
    InjOn (π ∘ backCuff o ho i s) (Ico 0 x) := by
  intro t ht u hu he
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff G _ _).mp he
  have hW : move hG g i = i := by
    by_contra hn
    exact Set.disjoint_left.mp (boundaryWall_disjoint U hb _ _ hn)
      ⟨_,ray_begin o ho i (s-t),hg⟩ (ray_begin o ho i (s-u))
  obtain ⟨k,hk⟩ := fix_shift hG o ho i hx g hW
  rw [backCuff,backCuff,ray_shift o ho i hk,ray_zero,ray_zero] at hg
  have h := (isometry_conjugateAxis _).injective hg
  have hp : 0 < x := hx.1
  rcases lt_trichotomy k 0 with h₁|h₁|h₁
  · have h₂ : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith [ht.1,hu.2]
  · rw [h₁,Int.cast_zero,zero_mul] at h
    linarith
  have h₂ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  nlinarith [ht.2,hu.1]

end WP.Geometry.HyperbolicGaps.Normal
