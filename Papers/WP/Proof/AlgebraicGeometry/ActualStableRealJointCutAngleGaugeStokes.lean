import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAnglePhaseGauge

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



variable (S : K.PatchList) (k : ℕ) (b : ℝ)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀

def gaugeTestFlux (j : ℕ) (δ s : ℝ) (l : b₀) (y : V) :=
  (W₁).weight l y * boundaryFlux (K.joinedLevel S k b 0 (i₀ l) y)
    (K.joinedLevel S k b a (i₀ l) y) (Weak.df (K.phaseGauge S k b (i₀ l)) y)
      (fderiv ℝ (K.radialTest S j δ s (i₀ l)) y)

theorem gauge_stokes (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (j : ℕ) {δ s r : ℝ} (hd : 0 < δ) (hs : 0 < s) (hu : 2 * s < r)
    (hr' : r ≤ a / 4)
    (hc : ∀ (i : J₀) (x : V), x ∈ K.strip i → K.moment i x < r → x ∈ K.unitRegion S i)
    (hw : ∀ (i : J₀) (y : V), y ∈ interior hr i →
      r / 2 ≤ K.moment i y → K.radialCut δ i y = 1) :
    (∀ l, Integrable (K.gaugeTestFlux S k b j δ s l)) ∧
      (∑ l, ∫ y, K.gaugeTestFlux S k b j δ s l y) = 0 := by
  have hd' := K.dense_barrier hK hT 0
  refine horizontal_mass (Y₀) (W₁) (FiniteCover.exchange S₀ V₀ V₀)
    (K.collar S) (K.collar_change S) (K.joinedLevel S k b 0)
    (fun i => Weak.df (K.phaseGauge S k b i))
    (K.joinedLevel S k b a) 0 (K.collar_open S) ?_
    (fun _ _ => K.joined_level_closed S k b 0) (fun _ _ => K.joined_level_closed S k b a)
    (fun _ _ => K.phase_gauge_pair S k b) (K.joined_level_compatible S k b 0)
    (K.phase_gauge_change S k b) (K.joined_level_compatible S k b a)
    (K.radialTest S j δ s) ?_ (fun _ _ hx hn => K.radial_off S hK j hd hs hr' hc hw hx hn hu) ?_
  · intro i y hy
    obtain ⟨τ,hn,h₁,h₂,_⟩ := K.self_kernel S k b hy
    exact ⟨τ,hn,h₁,h₂,fun _ => rfl⟩
  · intro i y hy
    have ha := (hd'.regular j i y hy.1.1).1
    have hb : ContDiffAt ℝ 1 (K.radialCut δ i) y := (K.radial_smooth δ hy.1.1.1).of_le (by simp)
    have hh := (rise_smooth s).contDiffAt.comp y (K.strip_smooth i hy.1)
    refine ((hb.mul ha).sub (hh.mul ha)).congr_of_eventuallyEq ?_
    filter_upwards [(K.collar_open S i).eventually_mem hy] with z hz
    simp only [radialTest,Pi.sub_apply,Set.indicator_of_mem hz]
    rfl
  intro e y hy hm
  rw [radialTest,radialTest,Pi.sub_apply,Pi.sub_apply,Set.indicator_of_mem hm,
    Set.indicator_of_mem hm,Set.indicator_of_mem ((K.collar_change S e y hy).mp hm),
    Set.indicator_of_mem ((K.collar_change S e y hy).mp hm),
    K.radial_change δ e y hy,hd'.invariant j e y hy hm.1.1,K.moment_change e y hy hm.1.1]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
