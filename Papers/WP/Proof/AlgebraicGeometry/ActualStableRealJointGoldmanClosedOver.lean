import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedFlow

/-! The normalized projection is open, surjective and has exactly the actual deck orbits. -/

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

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise

namespace Shore
open Metric Function
open Physical Physical.SmoothCurves Physical.Boundary
open Forget.Fibre Surface Weighted Filling Developing
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Stage1 WP.V5.Spectral.FilledWeightCocycle
open scoped Manifold

open Surface.Path
variable {g : ℕ} {h : 2 < 2 * g + 0}
    {i : Index (families h)} {x : RealModel (WP.dimension g 0)}
    [Smooth ((domains h).curve i (complexify (WP.dimension g 0) x)).prestable.projection]
    (flow : Surface.Path.MarkedFlow h i x)

local notation "d₀" => WP.dimension g 0
local notation "V₀" => RealModel d₀
local notation "Y₀" => Pieces.curve (domains h) i (complexify d₀ x)
local notation "P₀" => actualWPPeripheral g 0 h
local notation "R₀" => actualWPReference g 0 h
local notation "D₀" => actualWPPants g 0 h
local notation "W₀" => Deck (Subtype.val (R₀))
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0


variable {a : PSLAxis (flowImage flow).val} (S : CutSides a)

local notation "𝕄" => (flowEquiv flow)
local notation "Γ₀" => Subtype.val (flowImage flow)

def planeMap : ℂ → Surface h (Y₀) := flow.projection ∘ readPlane flow S

theorem over_eq (z : ℂ) : planeMap flow S z =
    flow.anchor (referenceProjection (R₀) (flow.F.symm (liftPoint S z))) := by
  rw [planeMap,comp_apply,MarkedFlow.projection,lift_read]

theorem over_onto (u : Surface h (Y₀)) : ∃ z ∈ upper, planeMap flow S z = u := by
  obtain ⟨y,hy,he⟩ := flow.projection_onto u (fun j => Fin.elim0 j)
  refine ⟨writePlane flow S y,chart_inside S _,?_⟩
  rw [planeMap,comp_apply,read_write flow S hy,he]

theorem over_open (V : Set ℂ) (hv : IsOpen V) (hV : V ⊆ upper) :
    IsOpen (planeMap flow S '' V) := by
  let E := flow.anchor ∘ referenceProjection (R₀)
  have he : planeMap flow S '' V = E '' (flow.F.symm '' (chartPoint S ⁻¹' V)) := by
    ext u
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨_,⟨liftPoint S z,?_,rfl⟩,(over_eq flow S z).symm⟩
      change chartPoint S (liftPoint S z) ∈ V
      rwa [chart_lift S (hV hz)]
    rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨chartPoint S y,hy,by rw [over_eq,lift_chart]; rfl⟩
  rw [he]
  exact complete_open (P₀) flow.anchor _ (flow.F.symm.isOpenMap _ (hv.preimage (chart_cont S)))

theorem over_orbit (z : ℂ) (hz : z ∈ upper) (y : ℂ) (hy : y ∈ upper) :
    planeMap flow S z = planeMap flow S y ↔ ∃ d : Deck Γ₀, coverMove S d z = y := by
  constructor
  · intro he
    obtain ⟨g,hg⟩ := (flow.projection_eq _ (read_inside flow S y)).mp he
    refine ⟨(𝕄) g,?_⟩
    have hd := (moving S).inside ((𝕄) g) z hz
    rw [← write_read flow S hd,read_move,MulEquiv.symm_apply_apply,hg,write_read flow S hy]
  rintro ⟨g,rfl⟩
  rw [planeMap,comp_apply,comp_apply,read_move,flow.deck_proj]

theorem free_move (z : ℂ) (_hz : z ∈ upper) (g l : Deck Γ₀)
    (he : coverMove S g z = coverMove S l z) : g = l := by
  let Γ := Deck Γ₀
  let _ : DiscreteTopology Γ := (flowImage flow).val.property.1
  let _ : IsCancelSMul Γ ℍ :=
    WP.V5.RootedHolonomy.isCancelSMul_of_discrete_no_finite_order Γ fun a ha => by
      obtain ⟨n,hn,he⟩ := ha.exists_pow_eq_one
      exact (flowImage flow).val.property.2 a n hn he
  exact IsCancelSMul.right_cancel (g : Γ) l (liftPoint S z)
    ((lift_move S g z).symm.trans ((congrArg (liftPoint S) he).trans (lift_move S l z)))

theorem over_disk (T : Forget.Fibre.System (Drop.forget h) (Y₀)) (k : Fin T.size) :
    ∃ b : ℂ → ℂ, ∀ z ∈ ball (0 : ℂ) (T.disk k).small.r,
      ContinuousAt b z ∧ b z ∈ upper ∧ planeMap flow S (b z) = parametrization h (T.disk k) z := by
  have hc (z) (hz : z ∈ ball (0 : ℂ) (T.disk k).small.r) :
      ContinuousAt (parametrization h (T.disk k)) z :=
    (diskChart h (Y₀) (T.disk k)).symm.continuousAt
      (ball_subset_ball (T.disk k).small_lt.le hz)
  obtain ⟨b,hb⟩ := complete_lift (P₀) flow.anchor (T.disk k).small.pos _ hc
  refine ⟨chartPoint S ∘ flow.F ∘ b,fun z hz => ⟨?_,chart_inside S _,?_⟩⟩
  · exact (chart_cont S).continuousAt.comp (flow.F.continuous.continuousAt.comp (hb z hz).1)
  rw [comp_apply,comp_apply,over_eq,lift_chart,flow.F.symm_apply_apply]
  exact (hb z hz).2

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
