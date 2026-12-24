import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowArea

/-! Reading a developing germ in any regular fibre of the actual metric. -/


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces

namespace Path

variable {g n : ℕ} {h : 2 < 2 * g + n}
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable {i : Index (families h)}
local notation "Y₀" u:max => Pieces.curve (domains h) i (c₀ u)

local notation "Rₙ" => actualWPReference g n h
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ g n

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

open Variation Physical.Liouville

local notation "base₁" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base₁)

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension g n)}
    [Smooth ((domains h).curve i (complexify (WP.dimension g n) x)).prestable.projection]
    (flow : MarkedFlow h i x)


open Pieces.Moving Pieces.Moving.FibreIntegral
local notation "X" => Surface h (Y₀ x)
local notation "a₀" => c₀ x
local notation "above₀" => Variation.above (hr := h) (j := i) (x := a₀)
local notation "place" => Point X₀
local notation "germ" => System.FamilyGerm (P := domains h) (j := i)
variable {z w : ℂ}
variable {B : Model (WP.dimension g n) × ℂ →
    Point ((domains h).family i).family.prestable.curve}
  {t : Point ((domains h).family i).family.prestable.curve → Model (WP.dimension g n) × ℂ}
  {a : Model (WP.dimension g n) × ℂ → ℂ}

variable {B' : Model (WP.dimension g n) × ℂ →
    Point ((domains h).family i).family.prestable.curve}
  {t' : Point ((domains h).family i).family.prestable.curve → Model (WP.dimension g n) × ℂ}
  {a' : Model (WP.dimension g n) × ℂ → ℂ} {z' : ℂ}
open Surface.Sphere

open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
open scoped Matrix.Norms.Elementwise
local notation "Jₙ" => Hermitian.J (WP.dimension g n)

local notation "X₁" y:max => Pieces.curve (domains h) i y
local notation "A₁" y:max => above (hr := h) (j := i) (x := y)

theorem MarkedFlow.read_area (U : UniformizesCurves h)
    (ha : flow.Reads w z B t a) :
    ∀ᶠ p in 𝓝 (a₀,z), ∃ _ : Smooth (X₁ p.1).prestable.projection,
      ∀ f : ℂ → Surface h (X₁ p.1), (∀ᶠ u in 𝓝 p.2, (A₁ p.1) (f u) = B (p.1,u)) →
      ReadsArea (develop h U (X₁ p.1) ∘ f) p.2 (poincareLog (flow.branch a) p) := by
  have ht : Tendsto (fun p : Y × ℂ => (c₀).symm p.1) (𝓝 (a₀,z)) (𝓝 x) := by
    simpa [Function.comp_def] using ((c₀).symm.continuous.comp continuous_fst).tendsto (a₀,z)
  filter_upwards [ht.eventually flow.target, ha.1.2.eventually_nhds, ha.2.eventually_nhds]
    with p hp hq hg
  rcases p with ⟨y,u⟩
  obtain ⟨s, rfl⟩ := (c₀).surjective y
  dsimp only at hp
  rw [ContinuousLinearEquiv.symm_apply_apply] at hp
  obtain ⟨hY,J,_,hb,hJ⟩ := hp
  let L := fun v => flow.U s (flow.F.symm (diskLift flow.b.toSL2R (a (c₀ s,v))))
  have he : (fun v => (L v : ℂ)) = fibreMap (flow.branch a) (c₀ s,u) := by
    funext v
    simp only [fibreMap, MarkedFlow.branch, MarkedFlow.transit, L,
      ContinuousLinearEquiv.symm_apply_apply]
  have hi : Tendsto (fun v => (c₀ s,v)) (𝓝 u) (𝓝 (c₀ s,u)) :=
    continuousAt_const.prodMk continuousAt_id
  refine ⟨hY, fun f hf => hb.reads U f L ?_ ?_ ?_⟩
  · rw [he]; exact hg.self_of_nhds.pull
  · rw [he]; filter_upwards [hi.eventually hg] with v hv using hv.2.2.1
  filter_upwards [hi.eventually hq, hf] with v hv hh
  unfold L
  rw [Homeomorph.symm_apply_apply]
  exact above_inj (hh.trans (hv.2.2.2.symm.trans (hJ _).symm))

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
