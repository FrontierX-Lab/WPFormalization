import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetRest

/-! Regularity of all re-marked weight functions. -/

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


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}

open Holonomy

local notation "L₀" => I₀ → ℝ

variable (A : Phase h p q)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞}

def sheetTurnPlot (k : WithTop ℕ∞) (m : E → X₀) (x : E) : Prop :=
  ContinuousAt m x ∧ ∀ (A : Phase h p q) (b : B₀),
    ContDiffAt ℝ k (sheetRest h A ∘ move (P₀) 0 C₀ b ∘ m) x ∧
    ContDiffAt ℝ k (phase h A ∘ move (P₀) 0 C₀ b ∘ m) x

theorem sheetTurn_plot_of_coords {m : E → X₀} {x : E} (hk : k ≤ ∞)
    (hu : ∀ {D : ReferencePants (R₀) (P₀) g} (F : ClassicalFNCoordinates D 0) (b : B₀),
      (∀ i : I₀, ContDiffAt ℝ k (cuff D i ∘ move (P₀) 0 C₀ b ∘ m) x) ∧
      ∀ i : I₀, ContDiffAt ℝ k (fun z => raw (intrinsicFN F) (move (P₀) 0 C₀ b (m z)) i) x) :
    sheetTurnPlot h (p := p) (q := q) k m x := by
  constructor
  · let F := actualWPStableFN g n h 0 (fun _ => le_rfl)
    let t := (intrinsicFN F).chart
    obtain ⟨hl,hr⟩ := hu F 1
    have he (z : E) : move (P₀) 0 C₀ 1 (m z) = m z := (C₀).action.one_smul _
    have hc : ContinuousAt (fun z => (t (m z)).val) x := by
      apply ContinuousAt.prodMk
      · refine continuousAt_pi.mpr fun i => ?_
        simp only [chart_length]
        simpa only [Function.comp_def,he] using (hl i).continuousAt
      refine continuousAt_pi.mpr fun i => ?_
      change ContinuousAt (fun z => raw (intrinsicFN F) (m z) i) x
      simpa only [he] using (hr i).continuousAt
    have hm : ContinuousAt (t ∘ m) x := Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hc
    simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using
      t.symm.continuous.continuousAt.comp hm
  intro B b
  obtain ⟨hl,hr⟩ := hu B.F b
  have hg : ContDiffAt ℝ k (Outside.gate B.D p q ∘ move (P₀) 0 C₀ b ∘ m) x := by
    apply Outside.gate_regular _ _ _ hk
    · let F := actualWPStableFN g n h 0 (fun _ => le_rfl)
      let t := (intrinsicFN F).chart
      obtain ⟨hl',hr'⟩ := hu F b
      have hc : ContinuousAt (fun z => (t (move (P₀) 0 C₀ b (m z))).val) x := by
        refine ContinuousAt.prodMk (continuousAt_pi.mpr fun i => ?_)
          (continuousAt_pi.mpr fun i => (hr' i).continuousAt)
        simp only [chart_length]
        exact (hl' i).continuousAt
      have hm : ContinuousAt (t ∘ move (P₀) 0 C₀ b ∘ m) x :=
        Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hc
      simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using
        t.symm.continuous.continuousAt.comp hm
    intro D
    obtain ⟨F⟩ := every_chart h D
    exact (hu F b).1
  have ht := turnRest_regular hk B.j B.level (l := fun z i => cuff B.D i (move (P₀) 0 C₀ b (m z)))
    (r := fun _ => 0) hl (fun _ => contDiffAt_const) (phase_positive h B _)
  exact ⟨ht.mul hg,
    (hr B.j).div (hl B.j) (phase_positive h B _ _).ne'⟩

theorem sheetTurn_plot_regular {m : V → X₀} {x : V} (hm : Represented m x) :
    sheetTurnPlot h (p := p) (q := q) 1 m x := by
  refine sheetTurn_plot_of_coords h (by simp) ?_
  intro D F b
  obtain ⟨u,hu,he⟩ := hm
  obtain ⟨a,ha⟩ := QuotientGroup.mk_surjective b
  change mappingClassOf (P₀) M₀ a = b at ha
  subst b
  have hr : Represented (move (P₀) 0 C₀ (mappingClassOf (P₀) M₀ a) ∘ m) x := by
    refine ⟨fun z => ⟨precompose (P₀) 0 a (u z),(C₀).admissible a (u z)⟩,
      fun w => hu (a.val.symm w),?_⟩
    filter_upwards [he] with z hz
    rw [Function.comp_apply,← hz]
    exact ((C₀).on_representatives _ _).symm
  exact ⟨hr.cuff_regular F,contDiffAt_pi.mp (intrinsic_smooth F hr).snd⟩

theorem sheetTurn_plot_analytic {u : E → Raw} {x : E} (hu : AnalyticTraces u x) :
    sheetTurnPlot h (p := p) (q := q) ∞ (BorderedWP.toMarkedClass ∘ u) x := by
  refine sheetTurn_plot_of_coords h le_rfl ?_
  intro D F b
  obtain ⟨a,ha⟩ := QuotientGroup.mk_surjective b
  change mappingClassOf (P₀) M₀ a = b at ha
  subst b
  let v (z : E) : Raw := ⟨precompose (P₀) 0 a (u z),(C₀).admissible a (u z)⟩
  have hv : AnalyticTraces v x := fun w => hu (a.val.symm w)
  have he : move (P₀) 0 C₀ (mappingClassOf (P₀) M₀ a) ∘ (BorderedWP.toMarkedClass ∘ u) =
      BorderedWP.toMarkedClass ∘ v := funext fun z => (C₀).on_representatives a (u z)
  constructor
  · rw [he]
    exact fun i => (analytic_length F hv i).contDiffAt
  intro i
  apply (analytic_raw F hv i).contDiffAt.congr_of_eventuallyEq
  exact Eventually.of_forall fun z => congrArg (fun y => raw (intrinsicFN F) y i) (congrFun he z)

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
