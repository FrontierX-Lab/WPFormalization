import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPhaseContinuity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCentredUnique

/-! The normalized one-form and curvature from the locally finite phase atlas. -/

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


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}

open Holonomy


namespace TurnAtlas

variable {h} (T : TurnAtlas h p q)
local notation "d" => WP.dimension g n
local notation "I" => TurnAtlas.Index T
variable {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass (actualWPPeripheral g n h) 0}
    {x : RealModel (WP.dimension g n)}
variable {m' : RealModel (WP.dimension g n) → BorderedWP.MarkedClass (actualWPPeripheral g n h) 0}

theorem marking_forms (b : B₀) (hb : move (P₀) 0 (C₀) b ∘ m =ᶠ[𝓝 x] m') :
    T.angular m x = T.angular m' x ∧ T.horizontalForm m x = T.horizontalForm m' x := by
  obtain ⟨e,he⟩ := T.marking b
  have hf (i : I) : T.f (e i) ∘ m =ᶠ[𝓝 x] T.f i ∘ m' := by
    filter_upwards [hb] with y hy
    exact (he i (m y)).2.symm.trans (congrArg (T.f i) hy)
  have hr (i : I) : T.rho (e i) ∘ m =ᶠ[𝓝 x] T.rho i ∘ m' := by
    filter_upwards [hb,hf i] with y hy hz
    have hw := (he i (m y)).1.symm.trans (congrArg (T.w i) hy)
    change T.f (e i) (m y) = T.f i (m' y) at hz
    simp only [rho,Function.comp_apply,hw,hz]
  constructor
  · rw [angular,angular,← e.tsum_eq (T.arm m x)]
    apply tsum_congr
    intro i
    have he' : T.rho (e i) (m x) = T.rho i (m' x) := (hr i).self_of_nhds
    rw [arm,arm,he',angleForm,angleForm,(hf i).fderiv_eq]
  · rw [horizontalForm,horizontalForm,← e.tsum_eq (T.bend m x)]
    apply tsum_congr
    intro i
    rw [bend,bend,(hr i).fderiv_eq,angleForm,angleForm,(hf i).fderiv_eq]

theorem same_lift (hm : Represented m x) : ∀ᶠ y in 𝓝 x, Represented m y := by
  obtain ⟨u,hu,he⟩ := hm
  filter_upwards [regular_near hu,eventually_eventually_nhds.mpr he]
    with y hy ht using ⟨u,hy,ht⟩

end TurnAtlas
end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
