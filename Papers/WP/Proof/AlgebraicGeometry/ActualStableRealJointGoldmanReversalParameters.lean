import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReversalCusp
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeChamberTranslate
import Papers.WP.Proof.Geometry.SourceCoincidentPrimitiveTraces

/-! Transporting the actual angle reversal to an arbitrary primitive axial representative. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric Filter Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
namespace Holonomy.Goldman.Periods.Reflection

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.Topology PhysicalCuspLabels
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open RelativeHomeomorphGerm PlanarDiskCollarGerm
open WP.V5.Local.MarkedReference WP.V5.Local.BorderedSource WP.Topology.PlaneIsotopy
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap Filling.Developing.Mirror

open WP.V5.BoundaryRelabelProposal WP.External.HyperbolicPacking

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
local notation "π" => OrbitSurface.projection Δ

theorem reversal_parameters (p q : PrimitiveAxis (DeckGroup Δ) univ)
    (hq : Classes.classOf Δ p = Classes.classOf Δ q) (G : ℍ ≃ₜ ℍ)
    (hDeck : ∀ (d : Δ) (y : ℍ), π (G (d • y)) = π (G y))
    (h : ∀ t, π (G (q.axis t)) = π (q.axis (-t))) :
    ∃ (δ : Δ) (r : ℝ), ∀ t, G (p.axis t) = δ • p.axis (r - t) := by
  obtain ⟨d,hd⟩ := native_same_class_axis_translate Δ p q hq
  have hD : Isometry (fun t => d • p.axis t) :=
    (isometry_smul ℍ (d : SL(2,ℝ))).comp p.isometry
  rw [← range_comp] at hd
  obtain ⟨b,hb⟩ := actual_coincident_axis_parameters _ _ q.isometry hD hd.subset
  have hs : ∃ r : ℝ, ∀ t, π (G (p.axis t)) = π (p.axis (r - t)) := by
    have he (t k : ℝ) (h₀ : d • p.axis t = q.axis k) : π (p.axis t) = π (q.axis k) := by
      rw [← h₀,OrbitSurface.projection_smul]
    have hg (y : ℍ) : π (G (d • y)) = π (G y) := by
      exact hDeck d y
    rcases hb with hb|hb
    · refine ⟨-2*b, fun t => ?_⟩
      rw [← hg,hb,h,he _ _ (hb (-2*b - t))]
      ring_nf
    refine ⟨2*b,fun t => ?_⟩
    rw [← hg,hb,h,he _ _ (hb (2*b - t))]
    ring_nf
  obtain ⟨r,hr⟩ := hs
  obtain ⟨δ,hδ⟩ := original_real_curve_lift_from_pointwise_projection Δ
    (fun t => G (p.axis t)) (fun t => p.axis (r-t)) (G.continuous.comp p.isometry.continuous)
    (p.isometry.continuous.comp (continuous_const.sub continuous_id)) hr
  exact ⟨δ,r,hδ⟩

end Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
