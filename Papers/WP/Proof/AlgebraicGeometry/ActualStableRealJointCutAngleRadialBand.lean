import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleCompactLimit

/-! Compare the angular term of the level integral on the whole physical annulus. -/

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

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "hr₁" => stable_succ hr

local notation "J₀" => Index (families hr₁)
local notation "R₁" => comparisons hr₁
local notation "Z₁" => realDiagram R₁
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "V" => RealModel d₀

open Filter
open scoped _root_.Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)
local notation "D₁" => actualWPPants g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
local notation "ν₁" => actualWPStableMeasure g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)

open Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "G₁" => actualWPReference g (n + 1) (stable_succ hr)
local notation "mv" => BorderedWP.move (P₁) 0 (C₁)
local notation "π₁" => forgetMarking (P₁) 0
open Physical.Holonomy Weak


open Surface.Realizable WP.V5.Local.WeilPetersson
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x
local notation "B₂" j:max i:max x:max => (K.N.metrics.curvature 0 + K.correctionForm j) i x


open _root_.AlgebraicGeometry
local notation "A₀" => domains hr₁
local notation "c₁" => complexify d₀
local notation "F₀" => forget hr

local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Y₁" i:max x:max =>
  Pieces.curve (domains hr) (Projection.onIndex F₀ i) (Projection.onChart F₀ i (c₁ x))

local notation "Vd" => Model d₀
local notation "N₁" => BorderedWP.Moduli (P₁) 0
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₂" i:max y:max => Pieces.curve (domains hr₁) i y
local notation "T₁" t:max => pairTurn hr₁ 0 (Fin.succ t)
open Cycles Function

local notation "Dom" i:max => LocalChart.domain (FramedChart.coordinates (source hr i))
local notation "c₂" => ContinuousLinearEquiv.symm c₁

open _root_.CategoryTheory
local notation "Qd" => source hr

variable {i j : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}



local notation "ρ₀" => Collision.Weight.squared (W₀ t) (sectionAt hr t)

theorem radial_band_local {r : ℝ} (hp : 0 < r) (l : b₀) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ ((V₀).piece l).realSupport, y ∈ interior hr (i₀ l) →
      (ρ₀) (i₀ l) y < δ → K.moment (i₀ l) y < r := by
  apply compact_small ((V₀).piece l).compactReal
  intro x hx
  have hy : x ∈ (Y₀).chart (i₀ l) := ((V₀).piece l).inside hx
  by_cases hz : (sectionAt hr t).coord (i₀ l) x = 0
  · left
    have ht := collision_pair hr (sectionFN (F₁) K.waist) K.O K.J K.reads (i₀ l) hy t hz
    exact (ht.eventually (gt_mem_nhds hp)).filter_mono
      (nhdsWithin_mono _ (fun _ h => h.2))
  right
  have hh := (W₀ t).positive_sq (sectionAt hr t) hy hz
  refine ⟨_,half_pos hh,?_⟩
  have hc := ((W₀ t).smooth_sq (sectionAt hr t) (i₀ l)).contDiffAt
    (((Y₀).chartOpen _).mem_nhds hy)
  exact ((hc.continuousAt.eventually (lt_mem_nhds (half_lt_self hh))).mono
    fun _ h => h.le).filter_mono nhdsWithin_le_nhds

theorem radial_band {r : ℝ} (hp : 0 < r) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (i : J₀) (y : V), y ∈ interior hr i →
      r ≤ K.moment i y → K.radialCut δ i y = 1 := by
  filter_upwards [self_mem_nhdsWithin,eventually_all.mpr (K.radial_band_local hp)]
    with δ hd hδ i y hy hm
  change 0 < δ at hd
  have hy' : c₁ y ∈ (source hr i).coordinates.domain := hy.1
  obtain ⟨l,u,_⟩ := (V₀).covers i _ hy'
  let v := (V₀).piece l
  let e := branchArrow S₀ i v hy' (toFibre S₀ hy' v.inside u)
  have he : y ∈ (Y₀).overlap e := e.branch.center
  have hw : (Y₀).arrow e y ∈ v.realSupport := by
    change c₁ ((Y₀).arrow e y) ∈ v.support
    have hz : (Y₀).arrow e y = c₂ u.1.val := congrArg (c₂) e.branch.maps_center
    rw [hz,ContinuousLinearEquiv.apply_symm_apply]
    exact u.1.property
  have hv := (interior_on_arrow hr e y he).mp hy
  apply K.radial_above hd
  refine (half_le_self hd.le).trans (le_of_not_gt fun hs => hm.not_gt ?_)
  exact (K.moment_change e y he hy).trans_lt
    (hδ l _ hw hv (((W₀ t).invariant (sectionAt hr t) e y he).symm.trans_lt hs))

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
