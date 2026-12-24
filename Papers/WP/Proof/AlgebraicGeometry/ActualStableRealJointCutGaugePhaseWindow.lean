import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePhaseSection

/-! A local real angular coordinate and invariant weight at every regular collision. -/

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

theorem phase_window (hK : ActualReflection hr₁ K.J) (i : J₀) (x : V)
    (hx : x ∈ (Y₀).chart i) (hz : (sectionAt hr t).coord i x = 0)
    (hs : Smooth (Y₁ i x).prestable.projection) (U : Set V) (hU : U ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ U ∧ ∃ (v : V → ℝ) (b : V → ℝ → V) (B : V → ℝ) (w : V → ℂ),
      (∀ y, v y ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ y ∈ W, v y = 1) ∧ (∀ y ∉ U, v y = 0) ∧
      (∀ y ∈ interior hr i, ContinuousAt v y ∧
        RegularRead hr (K.projection i) (fun z => (v z : ℂ)) y) ∧
      ∃ L : Set V, IsOpen L ∧ x ∈ L ∧ tsupport v ⊆ L ∧ L ⊆ U ∧
        ∀ y ∈ L, y ∈ interior hr i → K.PhaseAt i U v b B w y := by
  obtain ⟨p,v,b,B,w,hp,hv,hv₁,hv',L,hL,hx',hLU,hsu,hd⟩ := K.phase_section hK i x hx hz hs U hU
  have hs' : tsupport (v ∘ (c₁)) ⊆ (c₁) ⁻¹' L := by
    apply Set.Subset.trans _ (Set.preimage_mono (f := (c₁)) hsu)
    exact closure_minimal (fun y hy => subset_closure (s := support v) hy)
      ((isClosed_tsupport v).preimage (c₁).continuous)
  have hl : (c₁) ⁻¹' L ⊆ U := by
    intro y hy
    have : c₂ (c₁ y) ∈ U := hLU hy
    rwa [ContinuousLinearEquiv.symm_apply_apply] at this
  let W := U ∩ {y | v (c₁ y) = 1}
  have hW : W ∈ 𝓝 x := inter_mem hU ((c₁).continuous.continuousAt.eventually hv₁)
  refine ⟨W,hW,Set.inter_subset_left,v ∘ (c₁),fun y r => c₂ (b (c₁ y) r),
    B ∘ (c₁),w ∘ (c₁),fun y => hv _,fun _ hy => hy.2,?_,?_,(c₁) ⁻¹' L,
    hL.preimage (c₁).continuous,hx',hs',hl,?_⟩
  · intro y hy
    exact not_ne_iff.mp fun hn => hy (hl (hs' (subset_closure hn)))
  · intro y hy
    obtain ⟨hc,hr'⟩ := hv' _ hy.1 hy.2.2
    exact ⟨hc.comp (c₁).continuous.continuousAt,K.read_measured i hy hp hr'⟩
  intro y hy hi
  exact K.real_phase_at i U p hp v b B w y hi (hd _ hy hi.2.2)


end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
