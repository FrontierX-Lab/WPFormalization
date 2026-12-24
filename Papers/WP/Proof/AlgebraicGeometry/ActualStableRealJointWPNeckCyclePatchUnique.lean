import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePhasePatch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleOrbitLimit

/-! Projection controls real lifts on the locus with trivial stabilizers. -/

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

local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "Q₁" => K.N.metrics.curvature 0

open _root_.AlgebraicGeometry
local notation "A₀" => domains hr₁
local notation "c₁" => complexify d₀
local notation "F₀" => forget hr

local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Y₁" i:max x:max =>
  Pieces.curve (domains hr) (Projection.onIndex F₀ i) (Projection.onChart F₀ i (c₁ x))


open Cycles


open CategoryTheory
local notation "Y₂" i:max x:max => Pieces.curve (domains hr₁) i (c₁ x)
local notation "T₁" t:max => pairTurn hr₁ 0 (Fin.succ t)

theorem patch_projection (e : Arrow S₀) {x : V} (hx : x ∈ (Y₀).overlap e)
    (hs : x ∈ interior hr ((Y₀).source e)) :
    K.projection ((Y₀).source e) x = K.projection ((Y₀).target e) ((Y₀).arrow e x) := by
  obtain ⟨b,hi,hj,hb,he⟩ := source_arrow hr e hx
  have h : x ∈ smoothOpen hr₁ b.i := hi.symm ▸ hs.2
  have hm := moduli_overlap hr K.waist K.J K.O b hb h
  change K.projection b.i x = K.projection b.j ((Z₁).arrow b x) at hm
  rw [hi,hj,he.self_of_nhds] at hm
  exact hm

theorem patch_transfer {i j : J₀} {x y : V} (hx : x ∈ interior hr i)
    (hy : y ∈ interior hr j) (he : K.projection i x = K.projection j y)
    (hf : Subsingleton (Y₂ i x ⟶ Y₂ i x)) :
    Subsingleton (Y₂ j y ⟶ Y₂ j y) := by
  unfold projection at he
  rw [K.J.point_eq hr₁ _ _ hx.2,K.J.point_eq hr₁ _ _ hy.2,K.J.classify] at he
  obtain ⟨b⟩ := he
  refine ⟨fun f g => ?_⟩
  apply (cancel_mono (Groupoid.inv b)).mp
  apply (cancel_epi b).mp
  exact hf.elim _ _

theorem patch_unique (i : J₀) (u v : ℝ → V) (hu : Continuous u) (hv : Continuous v)
    (h : ∀ s, u s ∈ interior hr i ∧ v s ∈ interior hr i ∧
      K.projection i (u s) = K.projection i (v s) ∧
      Subsingleton (Y₂ i(u s) ⟶ Y₂ i(u s))) (h₀ : u 0 = v 0) :
    ∀ s, u s = v s := by
  have he : (c₁) ∘ u = (c₁) ∘ v := by
    refine free_lift_unique hr i _ _ ((c₁).continuous.comp hu) ((c₁).continuous.comp hv)
      ?_ (congrArg (c₁) h₀)
    intro s
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h s
    unfold projection at h₃
    rw [K.J.point_eq hr₁ _ _ h₁.2,K.J.point_eq hr₁ _ _ h₂.2,K.J.classify] at h₃
    exact ⟨h₁.1,h₂.1,((source hr).orbit_eq _ _).mpr h₃,h₄⟩
  exact fun s => (c₁).injective (congrFun he s)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
