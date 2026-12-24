import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafAffineCurrent


/-! Lifting each unmarked point of a forgetful fibre disk to the marked developing cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "h₅" => (of_decide_eq_true rfl : 2 < 2 * 0 + 5)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 4
local notation "d₅" => WP.dimension 0 5
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄

local notation "V₄" => RealModel (WP.dimension 0 4)
local notation "c₄" => complexify (WP.dimension 0 4)
local notation "J₄" => Hermitian.J (WP.dimension 0 4)
local notation "W₄" => Deck (Subtype.val (actualWPReference 0 4 h₄))
variable {i : Index (families h₄)} {u : RealModel (WP.dimension 0 4)}
local notation "Y" => Pieces.curve (domains h₄) i (c₄ u)
variable [Smooth ((domains h₄).curve i (complexify (WP.dimension 0 4) u)).prestable.projection]
    (flow : MarkedFlow i u)
    (hx : complexify (WP.dimension 0 4) u ∈ (domains h₄ i).coordinates.domain)
    (S : Forget.Fibre.System (forget h₄)
      ((domains h₄).curve i (complexify (WP.dimension 0 4) u)))
    (k : Fin S.size) {z : ℂ}

open Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "φ₄" => leafLog fourMetric hx S k
local notation "G₄" p:max => Pieces.curve (domains h₄) i (Prod.fst p)

open scoped UpperHalfPlane
open Physical.Holonomy.Goldman.Periods.Filling.Developing

theorem leaf_inverse (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ j, (S.disk k).point z ≠ (Y).prestable.marks j)
    {a : B → ℂ} (ha : AnalyticAt ℂ a (c₄ u, z))
    (he : ∀ᶠ w in 𝓝 z, parametrization h₄ (S.disk k) w = loc h₄ (Y) false (a (c₄ u, w))) :
    let t := fibreMap a (c₄ u, z)
    deriv t z ≠ 0 ∧ ∃ b : ℂ → ℂ, AnalyticAt ℂ b z ∧ b z ∈ ball (0 : ℂ) 1 ∧
      flow.affineDisk ∘ b =ᶠ[𝓝 z] t ∧
      ∀ᶠ w in 𝓝 z, flow.projection (b w) = parametrization h₄ (S.disk k) w := by
  let t := fibreMap a (c₄ u, z)
  have ht : AnalyticAt ℂ t z := ha.comp (analyticAt_const.prod analyticAt_id)
  have hs := ball_subset_ball (S.disk k).small_lt.le hz
  have hr : t z ∈ range flow.affineBase := by
    apply (flow.base_range _).mpr
    intro j hj
    apply ho j
    have hp := he.self_of_nhds.trans hj
    exact (param_point h₄ (S.disk k) hs).symm.trans (congrArg Surface.point hp)
  obtain ⟨p, hp⟩ := hr
  let d := diskRead flow.b.toSL2R⁻¹ (flow.F p)
  have hd : d ∈ ball (0 : ℂ) 1 := diskRead_mem _ _
  have hq : flow.affineDisk d = t z := by
    have hh : diskLift flow.b.toSL2R d = flow.F p := by
      simpa only [inv_inv] using diskLift_read flow.b.toSL2R⁻¹ (flow.F p)
    change flow.affineBase (flow.F.symm (diskLift flow.b.toSL2R d)) = t z
    rw [hh, Homeomorph.symm_apply_apply, hp]
  obtain ⟨hg, hn⟩ := flow.affine_regular hd
  let r := HasStrictDerivAt.localInverse flow.affineDisk (deriv flow.affineDisk d) d
    hg.hasStrictDerivAt hn
  have hl : AnalyticAt ℂ r (flow.affineDisk d) := hg.analyticAt_localInverse hn
  have h₀ : r (flow.affineDisk d) = d := (hg.hasStrictDerivAt.eventually_left_inverse hn)
    |>.self_of_nhds
  have h₁ : ∀ᶠ w in 𝓝 (flow.affineDisk d), flow.affineDisk (r w) = w :=
    hg.hasStrictDerivAt.eventually_right_inverse hn
  rw [hq] at hl h₀ h₁
  let b := r ∘ t
  have h₂ : flow.affineDisk ∘ b =ᶠ[𝓝 z] t := ht.continuousAt.eventually h₁
  refine ⟨?_, b, hl.comp ht, (show b z = d from h₀).symm ▸ hd, h₂, ?_⟩
  · have hu := (isOpen_ball.eventually_mem hs).and he
    refine Uniformization.deriv_ne_zero_of_injOn ht hu ?_
    intro v hv w hw hvw
    exact (localEquiv h₄ (S.disk k)).symm.injOn hv.1 hw.1
      (hv.2.trans ((congrArg (loc h₄ (Y) false) hvw).trans hw.2.symm))
  filter_upwards [h₂, he] with w hw hv
  exact (flow.affine_projection (b w)).symm.trans
    ((congrArg (loc h₄ (Y) false) hw).trans hv.symm)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
