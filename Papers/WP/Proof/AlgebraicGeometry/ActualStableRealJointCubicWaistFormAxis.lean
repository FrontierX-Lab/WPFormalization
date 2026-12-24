import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistFormUnique
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistLine
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistDevelopAxis

/-! The actual marked-flow quadratic in an old-curve coordinate along the logarithmic axis. -/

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

def MarkedFlow.waistOldPoint (T : SL₂) (w : ℂ) : Point X₀ :=
  (F).total i (a₀) ((flow.projection (waistChart T (waistExp w))).point ≫ j₁)

def MarkedFlow.waistOldRead (T : SL₂) (c : Point X₀ → W × ℂ) (w : ℂ) : ℂ :=
  (c (flow.waistOldPoint hr i T w)).2

local notation "P₄" => MarkedFlow.waistOldPoint hr i flow T
local notation "X₄" => MarkedFlow.waistOldRead hr i flow T c

theorem MarkedFlow.waist_old_patch (k : Fin S.size) (hw : waistExp w ∈ flow.waistOpen S k T) :
    spinImage hr hx S k (a₀, flow.waistCoord S k T (waistExp w)) = (P₄) w := by
  rw [spin_image_at hr hx S k hw.2.2,flow.waist_coord_point S k hw]
  rfl

set_option maxHeartbeats 850000 in
-- Compose the actual fibre patch with the axis and use the square of its derivative.
theorem MarkedFlow.waist_old_log (hc : MarkedFlow.Control h₄ i flow)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (hw : 0 < (waistExp w).im) {R : ℝ} (hJ : ∀ y ∈ ball (0 : ℂ) R, H₀ J c (y₀, y))
    (he : chartIn hr i J c R x ((P₄) w)) (v : V) :
    AnalyticAt ℂ (X₄) w ∧
    flow.waistLogQ T v w = spinOldForm hr hx S J c (c₁ v) ((X₄) w) * deriv (X₄) w ^ 2 := by
  obtain ⟨k,hk⟩ := flow.waist_member S T hw
  let L := flow.waistCoord S k T ∘ waistExp
  let X := spinOldRead hr hx S k c
  have hL : AnalyticAt ℂ L w :=
    (flow.waist_coord_analytic S k hk).comp
      (show AnalyticAt ℂ waistExp w from
        Complex.analyticAt_iff_eventually_differentiableAt.mpr
          (Eventually.of_forall fun a => (waist_exp_deriv a).differentiableAt))
  have hp : (P₄) w = J (y₀,(X₄) w) := by
    unfold MarkedFlow.waistOldRead
    rw [← he.1,Prod.mk.eta,he.2.2]
  have hq := (flow.waist_old_patch hr i S hx k hk).trans hp
  obtain ⟨ha,_,hn,_⟩ := spin_old_read hr hx S k hk.2.2 (hJ ((X₄) w) he.2.1) hq
  have hg : (X₄) =ᶠ[𝓝 w] X ∘ L := by
    filter_upwards [(waist_exp_deriv w).continuousAt.eventually
      ((flow.waist_open S k T).eventually_mem hk)] with u hu
    exact congrArg (fun p => (c p).2) (flow.waist_old_patch hr i S hx k hu).symm
  have ha' : AnalyticAt ℂ X (L w) := ha
  refine ⟨(ha'.comp hL).congr hg.symm,?_⟩
  have hb : deriv X (L w) ≠ 0 := hn
  rw [hg.deriv_eq,deriv_comp _ ha'.differentiableAt hL.differentiableAt,
    flow.waist_log_chart S k hc ht hk,
    spin_old_form hr hx S k hk.2.2 (hJ ((X₄) w) he.2.1) hq,
    mul_pow]
  change fibre_quadratic (spin_domain hr hx) S k (c₁ v) (L w) * deriv L w ^ 2 =
    _ / deriv X (L w) ^ 2 * _
  rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hb)]
  rfl

end Surface.Path
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
