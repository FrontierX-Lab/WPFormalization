import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCapOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWitness
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutResidue
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCollisionDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetArcRank

/-! The actual stabilization coordinate is transverse even over singular old curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open _root_.AlgebraicGeometry CategoryTheory Filter
open scoped _root_.Topology ContDiff
open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "I₀" => Index (families (stable_succ hr))
local notation "R" => complexify d₀
local notation "V" => RealModel d₀
local notation "F" => forget hr

set_option maxHeartbeats 1500000 in
-- Use the true fixed target jet on an arbitrary stable fibre.
theorem collision_normal (t : Fin n) (j : I₀) {x : V} (hx : x ∈ (Y₀).chart j)
    (hz : (sectionAt hr t).coord j x = 0) :
    ∃ q : ℂ → V, q 0 = x ∧ ContDiff ℝ ∞ q ∧ AnalyticAt ℂ ((R) ∘ q) 0 ∧
      (∀ w, q w ∈ (Y₀).chart j) ∧
      (F).onChart j ∘ ((R) ∘ q) =ᶠ[𝓝 0] (fun _ => (F).onChart j ((R) x)) ∧
      (sectionAt hr t).coord j ∘ q =ᶠ[𝓝 0] id ∧
      ∀ ε, Tendsto (fun w => collisionAngular hr t ε j (q w)
        ![fderiv ℝ q w (Complex.I * w)]) (𝓝[≠] (0 : ℂ)) (𝓝 ((2 * Real.pi)⁻¹)) := by
  have hc := (section_zero hr t j x hx).mp hz
  have hrk := Fibre.Arc.collision_rank hr (F) (atlas (stable_succ hr))
    (comparisons hr) j hx t hc
  obtain ⟨v, hv, hw⟩ := (F).density_transverse hr (atlas hr)
    (atlas (stable_succ hr)) j hx t hz
  obtain ⟨p, hp, ha, h₀, hm, hbase, hsec, _⟩ :=
    Transverse.disk (Collision.dimension_succ hr)
      ((F).analytic j _ hx) ((F).analytic_density j t _ hx) hz hrk v hv hw
      (((source hr) j).coordinates.isOpen.mem_nhds hx)
  let q := (R).symm ∘ p
  have hq : ContDiff ℝ ∞ q := (R).symm.contDiff.comp hp
  have he : (R) ∘ q = p := funext fun z => (R).apply_symm_apply _
  have hi (w) : q w ∈ (Y₀).chart j := by
    change ((R) ∘ q) w ∈ ((source hr) j).coordinates.domain
    rw [he]
    exact hm _
  have ht : (sectionAt hr t).coord j ∘ q =ᶠ[𝓝 0] id := by
    change (F).density j t ∘ ((R) ∘ q) =ᶠ[𝓝 0] id
    rw [he]
    exact hsec
  refine ⟨q, ?_, hq, he.symm ▸ ha, hi, ?_, ht, fun ε => ?_⟩
  · rw [show q 0 = (R).symm (p 0) from rfl, h₀, ContinuousLinearEquiv.symm_apply_apply]
  · rw [he]
    exact hbase
  exact Collision.Weight.angle_disk (sectionAt hr t) (localized hr t ε) hq (hi 0) ht

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
