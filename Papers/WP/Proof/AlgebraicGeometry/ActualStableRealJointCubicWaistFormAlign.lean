import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistFormAxis

/-! Compare the actual flow with an aligned uniformizing map on the positive strip. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open Drop Drop.Genus

namespace Surface.Path

open Realizable

variable {g n : ℕ} (hr : 2 < 2 * g + n) (i : Index (families (stable_succ hr)))
local notation "h₄" => stable_succ hr
local notation "V" => RealModel (WP.dimension g (n + 1))
local notation "c₁" => complexify (WP.dimension g (n + 1))
local notation "F" => Drop.forget hr
local notation "P₀" => domains hr
local notation "Q" => Drop.source hr
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "W" => Model (WP.dimension g n)
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P₀ idx)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G₀)
local notation "H₀" => System.FamilyGerm (P := domains hr) (j := idx)
local notation "o₁" => LocalChart.point (FramedChart.coordinates (Q i))
local notation "G₁" => StableMarkedFamilyOver.family (Pieces.family Q i)
local notation "π₁" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₁)
local notation "SL₂" => SL(2, ℝ)
variable {x : RealModel (WP.dimension g (n + 1))}
    [Smooth ((domains (stable_succ hr)).curve i
      (complexify (WP.dimension g (n + 1)) x)).prestable.projection]
    (flow : MarkedFlow (stable_succ hr) i x)
    (S : System (Drop.forget (stable_succ hr)) ((domains (stable_succ hr)).curve i
      (complexify (WP.dimension g (n + 1)) x)))
    (hx : complexify (WP.dimension g (n + 1)) x ∈ (Drop.source hr i).coordinates.domain)

variable {J : Model (WP.dimension g n) × ℂ →
      Point ((domains hr).family ((Drop.forget hr).onIndex i)).family.prestable.curve}
    {c : Point ((domains hr).family ((Drop.forget hr).onIndex i)).family.prestable.curve →
      Model (WP.dimension g n) × ℂ}
variable {A T : SL(2, ℝ)} {w : ℂ}
local notation "a₀" => c₁ x
local notation "j₁" => pullback.fst (π₁) (o₁ (a₀))
local notation "y₀" => m₀ (a₀)

open WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily Physical.Holonomy.Goldman.Periods
open WP.V5.GenuineChildCut WP.V5.Local

local notation "R₁" => actualWPReference g (n + 1) h₄
local notation "Δ" => linearGroup (markedImage (flow.f x))
local notation "op" => oldPoint (Δ) ∘ OrbitSurface.projection (Δ)
local notation "P₄" => MarkedFlow.waistOldPoint hr i flow T
local notation "X₄" => MarkedFlow.waistOldRead hr i flow T c

variable (e : UniformizedBy (stable_succ hr) ((domains (stable_succ hr)).curve i
    (complexify (WP.dimension g (n + 1)) x)) (flow.f x)) (M : SL(2, ℝ))
local notation "P₅" z:max =>
  Projection.total (F) i (a₀) (Realizable.plane h₄ i e (waistAxis (M * A) z))
local notation "X₅" => Realizable.waistRead hr i e c ∘ waistDevelop (M * A)

theorem MarkedFlow.waist_old_point_eq
    (hw : ∀ z : ℍ, e.choose.symm ((op) (M • z)) =
      flow.anchor (referenceProjection (R₁) ((flow.U x).symm z)))
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (hz : 0 < (waistExp w).im) :
    (P₄) w = P₅ w := by
  let z := UpperHalfPlane.ofComplex (waistExp w)
  have he : waistChart T (waistExp w) = diskRead T z := by
    have hu := waist_chart_at T z
    have hz' : (z : ℂ) = waistExp w :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hz)
    rwa [hz'] at hu
  have ha : waistAxis (M * A) w = M • (A • z) := mul_smul M A z
  have hb : (flow.U x).symm (A • z) =
      flow.F.symm (diskLift flow.b.toSL2R (diskRead T z)) := by
    rw [← ht z,Homeomorph.symm_apply_apply]
  have hv : e.choose.symm ((op) (waistAxis (M * A) w)) =
      flow.projection (waistChart T (waistExp w)) := by
    rw [ha,hw,hb,MarkedFlow.projection,he]
  unfold MarkedFlow.waistOldPoint
  rw [← hv]
  rfl

theorem MarkedFlow.waist_old_read_eq (c : Point X₀ → W × ℂ)
    (hw : ∀ z : ℍ, e.choose.symm ((op) (M • z)) =
      flow.anchor (referenceProjection (R₁) ((flow.U x).symm z)))
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (hz : 0 < (waistExp w).im) :
    flow.waistOldRead hr i T c =ᶠ[𝓝 w]
      Realizable.waistRead hr i e c ∘ waistDevelop (M * A) := by
  filter_upwards [(waist_exp_deriv w).continuousAt.eventually
    (Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds hz))] with z h
  rw [MarkedFlow.waistOldRead,flow.waist_old_point_eq hr i e M hw ht h,
    Function.comp_apply,Realizable.waistRead,waistDevelop,UpperHalfPlane.ofComplex_apply]

end Surface.Path
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
