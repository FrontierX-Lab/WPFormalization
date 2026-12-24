import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeCenteredSection

/-! Pull the centered winding normalization back to the real chart. -/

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

theorem centered_patch (hK : ActualReflection hr₁ K.J) (i : J₀) (x : V)
    (hx : x ∈ (Y₀).chart i) (hz : (sectionAt hr t).coord i x = 0)
    (hs : Smooth (Y₁ i x).prestable.projection) :
    ∃ p : K.PhasePatch i, p.CenteredPatch ∧ ∀ᶠ y in 𝓝 x, p.weight y = 1 := by
  obtain ⟨U,hc,hU,hi⟩ := exists_compact_subset ((Y₀).chartOpen i) hx
  have hu := mem_interior_iff_mem_nhds.mp hU
  obtain ⟨p,v,b,B,w,hp,hv,hv₁,hv',L,hL,hx',hLU,hsu,hd⟩ :=
    K.centered_section hK i x hx hz hs U hu
  have hs' : tsupport (v ∘ (c₁)) ⊆ (c₁) ⁻¹' L := by
    apply Set.Subset.trans _ (Set.preimage_mono (f := (c₁)) hsu)
    exact closure_minimal (fun y hy => subset_closure (s := support v) hy)
      ((isClosed_tsupport v).preimage (c₁).continuous)
  have hl : (c₁) ⁻¹' L ⊆ U := by
    intro y hy
    have : c₂ (c₁ y) ∈ U := hLU hy
    rwa [ContinuousLinearEquiv.symm_apply_apply] at this
  let q : K.PhasePatch i := {
    weight := v ∘ (c₁)
    orbit := fun y r => c₂ (b (c₁ y) r)
    shift := B ∘ (c₁)
    unit := w ∘ (c₁)
    outer := U
    domain := (c₁) ⁻¹' L
    bounds := fun _ => hv _
    regular := by
      intro y hy
      obtain ⟨hc',hr'⟩ := hv' _ hy.1 hy.2.2
      exact ⟨hc'.comp (c₁).continuous.continuousAt,K.read_measured i hy hp hr'⟩
    isOpen := hL.preimage (c₁).continuous
    covered := hs'
    small := hl
    compact := hc
    inside := hi
    phase := fun y hy h => K.real_phase_at i U p hp v b B w y h (hd _ hy h.2.2).1 }
  refine ⟨q,?_,(c₁).continuous.continuousAt.eventually hv₁⟩
  intro y hy h
  have hh := centering_map (c₂) (z := (sectionAt hr t).coord i) (hd (c₁ y) hy h.2.2).2
  rw [ContinuousLinearEquiv.symm_apply_apply] at hh
  exact hh

end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
