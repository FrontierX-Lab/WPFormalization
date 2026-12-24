import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiLocal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePatchCollapse

/-! Local orbit lifts and contraction in real collision charts. -/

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

theorem patch_lift_nodes (hK : ActualReflection hr₁ K.J) (i : J₀) (x : V)
    (hx : x ∈ (Y₀).chart i) (hz : (sectionAt hr t).coord i x = 0)
    (hreturn : TurnsNearAll hr t) (U : Set V) (hU : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, y ∈ interior hr i → ∃ (m : X₁) (d : ℝ → Vd),
      π₁ m = K.projection i y ∧ d 0 = c₁ y ∧ Continuous d ∧
      ∀ r, c₂ (d r) ∈ U ∧ d r ∈ Dom i ∧
        Subsingleton ((Qd).curve i (d r) ⟶ (Qd).curve i (d r)) ∧
        ∃ hd : Smooth (Y₂ i(d r)).prestable.projection,
          K.J.proj (Y₂ i(d r)) hd = π₁ ((T₁ t) r m) := by
  obtain ⟨s,T,hT,ht,he,τ,hτ,h⟩ := reflected_projection hr K.J hK
  have hr' : 2 < 2 * g + (n + 1 - 2) := by simpa using K.stable
  have h₀ : c₁ x ∈ Dom i := hx
  have hz' : (sectionAt hr t).coord i (c₂ (c₁ x)) = 0 := by
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hU' : (c₂) ⁻¹' U ∈ 𝓝 (c₁ x) := (c₂).continuous.continuousAt (by
    rwa [ContinuousLinearEquiv.symm_apply_apply])
  obtain ⟨S,_,hnear,M,d,hd,hd₀,_,hd',_⟩ :=
    lifted_family_nodes hr i hr' h₀ t hz' s T hT ht he τ hτ
      (hreturn i h₀ hz' s T hT ht he τ hτ) _
      (inter_mem hU' (collision_free hr i h₀ t hz'))
  filter_upwards [(c₁).continuous.continuousAt.eventually hnear] with y hy hi
  let z : S := ⟨c₁ y,hy hi.2.2⟩
  have hh (r : ℝ) : c₂ (d z r) ∈ U ∧ d z r ∈ Dom i ∧
      Subsingleton ((Qd).curve i (d z r) ⟶ (Qd).curve i (d z r)) ∧
      ∃ hsm : Smooth (Y₂ i(d z r)).prestable.projection,
        K.J.proj (Y₂ i(d z r)) hsm = π₁ ((T₁ t) r (M z)) := by
    obtain ⟨hu,hi',hsm,u,hf,h'⟩ := hd' z r
    exact ⟨hu.1,hi',hu.2 hsm,hsm,(h _ _ u hf).trans h'⟩
  refine ⟨M z,d z,?_,hd₀ z,hd.comp (continuous_const.prodMk continuous_id),hh⟩
  have hu := (hh 0).2.2.2
  rw [hd₀,pairTurn_zero hr₁ hr' (Fin.succ_ne_zero t).symm] at hu
  unfold projection
  rw [K.J.point_eq hr₁ _ _ hi.2]
  exact hu.choose_spec.symm

theorem patch_collapse_nodes (hK : ActualReflection hr₁ K.J) (i : J₀) (x : V)
    (hx : x ∈ (Y₀).chart i) (hz : (sectionAt hr t).coord i x = 0)
    (hreturn : TurnsNearAll hr t)
    (p : K.PhasePatch i) (U : Set V) (hU : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, y ∈ p.domain → y ∈ interior hr i → ∀ s, p.orbit y s ∈ U := by
  filter_upwards [K.patch_lift_nodes hK i x hx hz hreturn U hU] with y hy hd hi
  obtain ⟨m,d,hm,h₀,hc,ha⟩ := hy hi
  obtain ⟨_,_,_,_,_,_,hb,hb',ht⟩ := p.phase y hd hi
  have he : d = (c₁) ∘ p.orbit y := by
    refine free_lift_unique hr i _ _ hc ((c₁).continuous.comp hb') ?_ ?_
    · intro s
      obtain ⟨_,hy',h₁',hsm,hq⟩ := ha s
      obtain ⟨_,_,hj,hj',_⟩ := ht s
      refine ⟨hy',hj.1,((Qd).orbit_eq _ _).mpr ?_,h₁'⟩
      apply (K.J.classify _ _ hsm hj.2.2).mp
      exact hq.trans ((hj' m hm).trans (K.J.point_eq hr₁ (sectionFN (F₁) K.waist) K.O hj.2))
    · rw [h₀,comp_apply,hb]
  intro s
  have h := (ha s).1
  rwa [he,comp_apply,ContinuousLinearEquiv.symm_apply_apply] at h

end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
