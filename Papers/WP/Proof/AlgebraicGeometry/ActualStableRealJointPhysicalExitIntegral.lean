import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalExitFibre

/-! Labelled pants on the reference surface, including when both ends are cusps. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable


open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {S : Fixed} {r d : ℕ} {w : S.Words} {a : Fin r → PSLAxis S.Source.val}


namespace Trinion

open FreeGroup (of)

local notation "Γ" => S.Source.val
variable {K : NeckCut S r w}

open WP.V5.Local.BasedCarrier
variable {w' : S.Words} {K' : NeckCut S r w'}

open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local.Statements


open MeasureTheory Filter
open scoped ENNReal
variable {i : Fin S.n} {L : List ℝ} (B : BoundaryList S i L) (v : Other L)

theorem Ends.integral (h : Ends S i (B.get v).val w)
    (q : ℝ → ℝ≥0∞) (hq : Measurable q) :
    AEMeasurable (fun t => q t * (exterior S.g v.val L t).content) ray ∧
    (∫⁻ x, wordSeries w (fun z => q z.2) (S.section_exists.choose x) ∂S.ν) =
      ∫⁻ t, q t * (exterior S.g v.val L t).content ∂ray := by
  obtain ⟨A⟩ := h.placement B v
  rw [wordMass_eq w (f := fun z => q z.2) (hq.comp measurable_snd)]
  exact (A.cutOfFree measurable_snd h.free).transport q hq _
    (word_subgroup_weight _).choose_spec.1 (word_subgroup_weight _).choose_spec.2

theorem exit_integral_nonnegative (hd : 0 < pantsDimension S.g S.n) :
    ∃ p : S.Words, Ends S i (B.get v).val p ∧
      ∀ a : ℝ, (∫⁻ x, wordSeries p (fun z => (Ioc 0 a).indicator (fun _ => 1) z.2)
        (S.section_exists.choose x) ∂S.ν) =
          ∫⁻ t in Ioc 0 a, (exterior S.g v.val L t).content ∂ray := by
  obtain ⟨p,h⟩ := choose_ends hd i _ (B.get v).property
  refine ⟨p,h,fun a => ?_⟩
  have ht := (h.integral B v _ (measurable_const.indicator measurableSet_Ioc :
    Measurable ((Ioc 0 a).indicator (fun _ => (1 : ℝ≥0∞))))).2
  rw [ht,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro t
  by_cases he : t ∈ Ioc 0 a <;> simp [he]

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
