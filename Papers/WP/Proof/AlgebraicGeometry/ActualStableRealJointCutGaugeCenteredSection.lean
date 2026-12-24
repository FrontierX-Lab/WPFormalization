import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePatchCollapse
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleCenteredTurn
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCyclePhysicalWeight

/-! Select a phase and a compactly supported weight for the same local turning orbits. -/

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


def Centering {Y : Type} (b : ℝ → Y) (z : Y → ℂ) (y : Y) (D : ℝ) (w : ℂ) : Prop :=
  ∃ B : ℝ, Centered b z B ∧ ‖unitPhase (z y) B‖ = 1 ∧
    D = realCorrection (z y) B w ∧
    ∀ d : ℝ, (∀ r, ‖z (b r)‖ ≤ d) → ‖w - unitPhase (z y) B‖ ≤ 2 * d

theorem centering_map {Y Z : Type} (f : Y → Z) {b : ℝ → Y} {z : Z → ℂ}
    {y : Y} {D : ℝ} {w : ℂ} (h : Centering b (z ∘ f) y D w) :
    Centering (f ∘ b) z (f y) D w := by
  obtain ⟨B,⟨H,k,hc,he,hk,hb,hB,hh⟩,hu,hD,hf⟩ := h
  exact ⟨B,⟨H,k,hc,he,hk,fun a => congrArg f (hb a),hB,hh⟩,hu,hD,hf⟩

def PhasePatch.CenteredPatch {K : MeasuredCut hr t a} {i : Index (families (stable_succ hr))}
    (p : K.PhasePatch i) : Prop :=
  ∀ y ∈ p.domain, y ∈ interior hr i →
    Centering (p.orbit y) ((sectionAt hr t).coord i) y (p.shift y) (p.unit y)

theorem centered_section (hK : ActualReflection hr₁ K.J) (i : J₀) (x : V)
    (hx : x ∈ (Y₀).chart i) (hz : (sectionAt hr t).coord i x = 0)
    (hs : Smooth (Y₁ i x).prestable.projection) (U : Set V) (hU : U ∈ 𝓝 x) :
    ∃ (p : Vd → N₁) (v : Vd → ℝ) (b : Vd → ℝ → Vd) (B : Vd → ℝ) (w : Vd → ℂ),
      (∀ y ∈ interior hr i, p (c₁ y) = K.projection i y) ∧
      (∀ y, v y ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ᶠ y in 𝓝 (c₁ x), v y = 1) ∧
      (∀ y ∈ Dom i, Smooth (Y₂ i y).prestable.projection → ContinuousAt v y ∧
        RegularRead hr p (fun z => (v z : ℂ)) y) ∧
      ∃ L : Set Vd, IsOpen L ∧ c₁ x ∈ L ∧ L ⊆ (c₂) ⁻¹' U ∧ tsupport v ⊆ L ∧
        ∀ y ∈ L, Smooth (Y₂ i y).prestable.projection →
          ComplexPhaseAt (hr := hr) t i U p v b B w y ∧
            Centering (b y) ((sectionAt hr t).coord i ∘ (c₂)) y (B y) (w y) := by
  obtain ⟨T,e,hT,ht,he,τ,hτ,hj⟩ := hK
  have hr' : 2 < 2 * g + (n + 1 - 2) := by simpa using K.stable
  have h₀ : c₁ x ∈ Dom i := hx
  have hz' : (sectionAt hr t).coord i (c₂ (c₁ x)) = 0 := by
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hU' : (c₂) ⁻¹' U ∈ 𝓝 (c₁ x) := (c₂).continuous.continuousAt (by
    rwa [ContinuousLinearEquiv.symm_apply_apply])
  obtain ⟨p,b,B,w,hp,hw⟩ := centered_unit_turn hr i hr' h₀ t hz' hs e T hT ht he τ hτ _ hU'
  let z := (sectionAt hr t).coord i ∘ (c₂)
  let D := fun y => realCorrection (z y) (B y) (w y)
  obtain ⟨L,hL,ho,hx'⟩ := mem_nhds_iff.mp (inter_mem hU' hw)
  obtain ⟨Z,⟨hZ,hc⟩,hz₀⟩ := (compact_basis_nhds _).mem_iff.mp (ho.mem_nhds hx')
  obtain ⟨W,hW,_,v,hv,hv₁,hv₀,hv',hb⟩ :=
    physical_weight hr i hr' h₀ t hz' hs e T hT ht he τ hτ p b L (ho.mem_nhds hx') hp (by
      intro y hy hy'
      obtain ⟨hd,_,_,_,he',hb',_,_,_,_,_,_,_,_,ha⟩ := (hL hy).2 hy'
      refine ⟨hd,he',hb',fun r => ?_⟩
      obtain ⟨h₁',_,h₂,h₃,h₄,h₅,_⟩ := ha r
      exact ⟨h₁',h₂,h₃,h₄,h₅⟩) Z hZ
  refine ⟨p,v,b,D,w,K.read_through i τ hj hp,hv,?_,hv',
    L,ho,hx',fun _ hy => (hL hy).1,?_,?_⟩
  · filter_upwards [hW] with y hy using hv₁ y hy
  · apply Set.Subset.trans _ hz₀
    exact closure_minimal (fun y hy => Classical.byContradiction fun h => hy (hv₀ y h))
      hc.isClosed
  intro y hy hy'
  obtain ⟨_,_,ha,hB,hb₀,hb',hf,hf',hw₀,hw',hn,hd,hc₀,he₀,ha'⟩ := (hL hy).2 hy'
  have hc' := realCorrection_continuous (z := z) hB hf hf' hw₀ hn hd
  have he' := realCorrection_eq hf' hn hd
  refine ⟨?_,B y,hc₀,hf',rfl,he₀⟩
  refine ⟨ha,hc',he',hw₀,hw',hn,hb₀,hb',fun r => ?_⟩
  obtain ⟨h₁',h₂,h₃,h₄,h₅,h₆,_,h₇,_⟩ := ha' r
  exact ⟨h₁',h₂,h₃,h₄,h₅,h₆,h₇,hb y hy hy' r⟩


end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
