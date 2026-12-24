import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCollisionSupport
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionTransverse

/-! The local multiplicity of a transverse geometric collision in the fixed source atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)


open Forget Pieces Forget.Descent
open Collision (stable_succ dimension_succ markedLine)
open Collision.FibrePatch
namespace Drop

local notation "hr₁" => stable_succ hr

attribute [local instance] finiteType
local notation "R₀" => comparisons hr
local notation "S₀" => arrows hr
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

open MeasureTheory
local notation "T₀" => markedProjection hr
local notation "D₀" => dimension_succ hr
local notation "C₀" => sourceConnections hr
local notation "Z₀" => logarithmicConnection hr


local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "W₀" => exceptionWeight U₀ V₀ T₀


open Collision.Weight Metric Set
local notation "e₀" => WP.dimension g (n + 1)

set_option maxHeartbeats 1500000 in
-- Read the derivative in the original complex frame before integrating in real coordinates.
theorem local_intersection (t : Fin n) (i : Index (families hr₁))
    (p : ℂ → Model (WP.dimension g (n + 1))) (hp : AnalyticAt ℂ p 0)
    (hi : p 0 ∈ ((source hr) i).coordinates.domain)
    (hc : Projection.collides (Clutch.Contract.stableSystem hr) (source hr) i t (p 0))
    (hd : deriv ((forget hr).density i t ∘ p) 0 ≠ 0) {U : Set ℂ} (hU : U ∈ 𝓝 0) :
    let q := (complexify e₀).symm ∘ p
    ∃ r > 0, closedBall 0 r ⊆ U ∧ MapsTo q (closedBall 0 r) ((realDiagram S₀).chart i) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (readDisk (localized hr t ε) i q) (ball 0 r) ∧
        (∫ z in ball 0 r, readDisk (localized hr t ε) i q z) = 1 := by
  let q := (complexify e₀).symm ∘ p
  have he (z) : complexify e₀ (q z) = p z := (complexify e₀).apply_symm_apply _
  have hi' : q 0 ∈ (realDiagram S₀).chart i := by
    change complexify e₀ (q 0) ∈ ((source hr) i).coordinates.domain
    rwa [he]
  have hz : (sectionAt hr t).coord i (q 0) = 0 :=
    (section_zero hr t i _ hi').mpr (by rwa [he])
  have hf : (sectionAt hr t).coord i ∘ q = (forget hr).density i t ∘ p := by
    funext z
    change (forget hr).density i t (complexify e₀ (q z)) = _
    rw [he]
    rfl
  have ha : AnalyticAt ℂ ((sectionAt hr t).coord i ∘ q) 0 := by
    rw [hf]
    exact ((forget hr).analytic_density i t _ hi).comp hp
  let V := U ∩ {z | AnalyticAt ℂ p z}
  have hv : V ∈ 𝓝 0 := inter_mem hU hp.eventually_analyticAt
  have hq : ContDiffOn ℝ ∞ q V := fun _ h =>
    ((complexify e₀).symm.contDiff.contDiffAt.comp _
      ((show AnalyticAt ℂ p _ from h.2).restrictScalars (𝕜 := ℝ)).contDiffAt).contDiffWithinAt
  obtain ⟨r,hr,hr',hm,ht⟩ := (W₀ t).transverse (sectionAt hr t) (E₀ t) hv hq
    hi' ha hz (by rwa [hf])
  exact ⟨r,hr,hr'.trans inter_subset_left,hm,ht⟩
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
