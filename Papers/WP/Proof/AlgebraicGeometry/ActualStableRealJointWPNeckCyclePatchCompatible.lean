import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCyclePatchUnique
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePhasePatch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleOrbitLimit

/-! An overlap arrow carries the full orbit on the locus with trivial stabilizers. -/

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

theorem patch_turn (i : J₀) (p : K.PhasePatch i) (y : V) (hy : y ∈ p.domain)
    (hi : y ∈ interior hr i) : p.orbit y 0 = y ∧ Continuous (p.orbit y) ∧
    ∀ s, p.orbit y s ∈ interior hr i ∧
      ∀ m : X₁, π₁ m = K.projection i y → π₁ ((T₁ t) s m) = K.projection i (p.orbit y s) := by
  obtain ⟨_,_,_,_,_,_,h₀,hc,h⟩ := p.phase y hy hi
  exact ⟨h₀,hc,fun s => ⟨(h s).2.2.1,(h s).2.2.2.1⟩⟩

theorem patch_compatible (e : Arrow S₀)
    (p : K.PhasePatch ((Y₀).source e)) (q : K.PhasePatch ((Y₀).target e))
    (y : V) (hy : y ∈ p.domain) (hz : (Y₀).arrow e y ∈ q.domain)
    (hi : y ∈ interior hr ((Y₀).source e))
    (ho : ∀ s, p.orbit y s ∈ (Y₀).overlap e ∧
      Subsingleton (Y₂((Y₀).source e)(p.orbit y s) ⟶ Y₂((Y₀).source e)(p.orbit y s))) :
    ∀ s, q.orbit ((Y₀).arrow e y) s = (Y₀).arrow e (p.orbit y s) := by
  obtain ⟨h₀,hc,hp⟩ := K.patch_turn _ p y hy hi
  have hx : y ∈ (Y₀).overlap e := h₀ ▸ (ho 0).1
  obtain ⟨h₁,hd,hq⟩ := K.patch_turn _ q _ hz ((interior_on_arrow hr e y hx).mp hi)
  have h : Continuous ((Y₀).arrow e ∘ p.orbit y) :=
    ((Y₀).smooth e).continuousOn.comp_continuous hc fun s => (ho s).1
  refine K.patch_unique ((Y₀).target e) _ _ hd h ?_ ?_
  · intro s
    obtain ⟨m,hm⟩ := Quot.exists_rep (K.projection ((Y₀).source e) y)
    have he := ((hq s).2 (toMarkedClass m) (hm.trans (K.patch_projection e hx hi))).symm.trans
      ((hp s).2 (toMarkedClass m) hm)
    exact ⟨(hq s).1,(interior_on_arrow hr e _ (ho s).1).mp (hp s).1,
      he.trans (K.patch_projection e (ho s).1 (hp s).1),
      K.patch_transfer (hp s).1 (hq s).1 he.symm (ho s).2⟩
  rw [h₁,h₀]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
