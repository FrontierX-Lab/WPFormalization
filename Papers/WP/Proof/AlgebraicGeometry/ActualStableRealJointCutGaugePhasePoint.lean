import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePhaseRead

/-! Real coordinates carry the unit phase and the weight of the moving complex chart. -/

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

def PhaseAt (i : J₀) (U : Set V) (v : V → ℝ)
    (b : V → ℝ → V) (B : V → ℝ) (w : V → ℂ) (y : V) : Prop :=
  K.moment i y < turnRadius ^ 2 / 2 ∧ ContinuousAt B y ∧
    unitPhase ((sectionAt hr t).coord i y) (B y) = w y ∧ ContinuousAt w y ∧
    RegularRead hr (K.projection i) w y ∧ ‖w y‖ = 1 ∧ b y 0 = y ∧ Continuous (b y) ∧
    ∀ r, ContinuousAt (uncurry b) (y,r) ∧ b y r ∈ U ∧ b y r ∈ interior hr i ∧
      (∀ m : X₁, π₁ m = K.projection i y → π₁ ((T₁ t) r m) = K.projection i (b y r)) ∧
      (∀ d, b (b y r) d = b y (d + r)) ∧ w (b y r) = w y * wave r ∧ v (b y r) = v y

def ComplexPhaseAt (t : Fin n) (i : J₀) (U : Set V) (p : Vd → N₁) (v : Vd → ℝ)
    (b : Vd → ℝ → Vd) (B : Vd → ℝ) (w : Vd → ℂ) (y : Vd) : Prop :=
  pairMoment 0 t.succ (p y) < turnRadius ^ 2 / 2 ∧ ContinuousAt B y ∧
    unitPhase ((sectionAt hr t).coord i (c₂ y)) (B y) = w y ∧ ContinuousAt w y ∧
    RegularRead hr p w y ∧ ‖w y‖ = 1 ∧ b y 0 = y ∧ Continuous (b y) ∧
    ∀ r, ContinuousAt (uncurry b) (y,r) ∧ c₂ (b y r) ∈ U ∧ b y r ∈ Dom i ∧
      Smooth (Y₂ i(b y r)).prestable.projection ∧
      (∀ m : X₁, π₁ m = p y → π₁ ((T₁ t) r m) = p (b y r)) ∧
      (∀ d, b (b y r) d = b y (d + r)) ∧ w (b y r) = w y * wave r ∧ v (b y r) = v y

theorem real_covered (i : J₀) {y : Vd} (hy : y ∈ Dom i)
    (h : Smooth (Y₂ i y).prestable.projection) : c₂ y ∈ interior hr i := by
  have hy' : c₁ (c₂ y) ∈ Dom i := by rwa [ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨hy',((select hr).choose i).inside hy',?_⟩
  rwa [ContinuousLinearEquiv.apply_symm_apply]

theorem real_phase_at (i : J₀) (U : Set V) (p : Vd → N₁)
    (hp : ∀ x ∈ interior hr i, p (c₁ x) = K.projection i x)
    (v : Vd → ℝ) (b : Vd → ℝ → Vd) (B : Vd → ℝ) (w : Vd → ℂ)
    (y : V) (hy : y ∈ interior hr i) (h : ComplexPhaseAt (hr := hr) t i U p v b B w (c₁ y)) :
    K.PhaseAt i U (v ∘ (c₁)) (fun z r => c₂ (b (c₁ z) r)) (B ∘ (c₁)) (w ∘ (c₁)) y := by
  obtain ⟨ht,hB,hE,hc,hR,hn,h₀,hb,ha⟩ := h
  refine ⟨?_,hB.comp (c₁).continuous.continuousAt,?_,hc.comp (c₁).continuous.continuousAt,
    K.read_measured i hy hp hR,hn,?_,(c₂).continuous.comp hb,?_⟩
  · change pairMoment 0 t.succ (K.projection i y) < _
    rwa [← hp y hy]
  · rwa [ContinuousLinearEquiv.symm_apply_apply] at hE
  · simp only [h₀,ContinuousLinearEquiv.symm_apply_apply]
  intro r
  obtain ⟨hc',hu,hd,hs,hm,he,hw,hv⟩ := ha r
  have hi := real_covered (hr := hr) i hd hs
  refine ⟨?_,hu,hi,?_,?_,?_,?_⟩
  · have hF : ContinuousAt (fun z : V × ℝ => (c₁ z.1,z.2)) (y,r) := by fun_prop
    have hh : ContinuousAt (uncurry b ∘ fun z : V × ℝ => (c₁ z.1,z.2)) (y,r) :=
      hc'.comp (f := fun z : V × ℝ => (c₁ z.1,z.2)) hF
    exact (c₂).continuous.continuousAt.comp hh
  · intro m hq
    rw [← hp _ hi,ContinuousLinearEquiv.apply_symm_apply]
    exact hm m (hq.trans (hp y hy).symm)
  · intro d
    simp only [ContinuousLinearEquiv.apply_symm_apply,he]
  · simp only [comp_apply,ContinuousLinearEquiv.apply_symm_apply,hw]
  · simp only [comp_apply,ContinuousLinearEquiv.apply_symm_apply,hv]


end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
