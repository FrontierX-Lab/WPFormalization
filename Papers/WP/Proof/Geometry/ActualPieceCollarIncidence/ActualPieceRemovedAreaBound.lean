import Papers.WP.Proof.Geometry.ActualPieceCollarIncidence.ActualBoundaryClassCount
import Papers.WP.Proof.Geometry.ActualCutRestrictionH1.ActualClosedCutArea
import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualFiniteTrimmedArea

/-! A coarse but genuine per-piece O(b) removed-area bound. Each actually
meeting original class contributes at most its entire 2b collar; different
incident classes inject into the original physical-boundary components.
This does not claim the sharper b-per-inward-half identity. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)

include hs hd hz hb hsmall

open Classical in
theorem actual_piece_meeting_class_count_le :
    (F.filter fun c => ∃ x ∈ pieceDomain Gamma F z,
      OrbitSurface.projection Gamma x ∈ actualPrimitiveTrimmingCollar Gamma c b).card ≤
      Nat.card (ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z))) := by
  classical
  let A := F.filter fun c => ∃ x ∈ pieceDomain Gamma F z,
    OrbitSurface.projection Gamma x ∈ actualPrimitiveTrimmingCollar Gamma c b
  let I := {c : F // ∃ delta : Gamma,
    axisLift Gamma c.val delta ⊆ frontier (pieceDomain Gamma F z)}
  have hf (c : A) : ∃ delta : Gamma,
      axisLift Gamma c.val delta ⊆ frontier (pieceDomain Gamma F z) := by
    obtain ⟨hc, x, hx, hm⟩ := Finset.mem_filter.mp c.property
    exact actual_meeting_collar_has_boundary_lift Gamma F hs hd z hz c.val hc b (hb c.val hc)
      hsmall x hx hm
  let f (c : A) : I := ⟨⟨c.val, (Finset.mem_filter.mp c.property).1⟩, hf c⟩
  have hinj : Function.Injective f := by
    intro c d he
    exact Subtype.ext (congrArg (fun x : I => x.val.val) he)
  have hAI : A.card ≤ Nat.card I := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
      Nat.card_le_card_of_injective f hinj
  exact hAI.trans (actual_boundary_incident_class_count_le Gamma F hs hd z hz)

theorem actual_piece_removed_area_le_boundary_count :
    canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)
      ((closedPieceAmbientMap Gamma F z) ⁻¹' actualRemovedCollars Gamma F b) ≤
      (Nat.card (ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z))) :
        ℝ≥0∞) * ENNReal.ofReal (2 * b) := by
  classical
  let A := F.filter fun c => ∃ x ∈ pieceDomain Gamma F z,
    OrbitSurface.projection Gamma x ∈ actualPrimitiveTrimmingCollar Gamma c b
  let V (c : Classes.Primitive Gamma) := (closedPieceAmbientMap Gamma F z) ⁻¹'
    actualPrimitiveTrimmingCollar Gamma c b
  let mu := canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)
  have hunion : (closedPieceAmbientMap Gamma F z) ⁻¹' actualRemovedCollars Gamma F b =
      ⋃ c ∈ A, V c := by
    ext q
    constructor
    · intro hq
      obtain ⟨c, hq⟩ := mem_iUnion.mp hq
      obtain ⟨hc, hqc⟩ := mem_iUnion.mp hq
      refine mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨?_, hqc⟩⟩
      apply Finset.mem_filter.mpr
      refine ⟨hc, ?_⟩
      obtain ⟨x, hx, he⟩ := q.property
      refine ⟨x, hx, ?_⟩
      change ambientMap Gamma F z q.val ∈ actualPrimitiveTrimmingCollar Gamma c b at hqc
      rwa [← he, ambientMap_project] at hqc
    · intro hq
      obtain ⟨c, hq⟩ := mem_iUnion.mp hq
      obtain ⟨hc, hqc⟩ := mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨(Finset.mem_filter.mp hc).1, hqc⟩⟩
  have hmass (c : Classes.Primitive Gamma) (hc : c ∈ A) : mu (V c) ≤ ENNReal.ofReal (2 * b) := by
    have hcF := (Finset.mem_filter.mp hc).1
    rw [(actual_closed_cut_measurePreserving Gamma F z hz).measure_preimage
      (actualPrimitiveTrimmingCollar_open Gamma c b).measurableSet.nullMeasurableSet,
      Measure.restrict_apply (actualPrimitiveTrimmingCollar_open Gamma c b).measurableSet]
    exact (measure_mono inter_subset_left).trans
      (actual_trimmed_primitive_collar_area_le Gamma c (hs c hcF) b (hb c hcF) hsmall)
  calc
    _ = mu (⋃ c ∈ A, V c) := congrArg mu hunion
    _ ≤ ∑ c ∈ A, mu (V c) := measure_biUnion_finset_le A V
    _ ≤ ∑ _c ∈ A, ENNReal.ofReal (2 * b) := Finset.sum_le_sum fun c hc => hmass c hc
    _ = (A.card : ℝ≥0∞) * ENNReal.ofReal (2 * b) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_left (Nat.cast_le.mpr
      (actual_piece_meeting_class_count_le Gamma F hs hd z hz b hb hsmall)) _

theorem actual_piece_mass_le_trimmed_plus_boundary_loss :
    canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z) univ ≤
      canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)
        ((closedPieceAmbientMap Gamma F z) ⁻¹' actualTrimmedAmbient Gamma F b) +
      (Nat.card (ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z))) :
        ℝ≥0∞) * ENNReal.ofReal (2 * b) := by
  let mu := canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)
  have hm : MeasurableSet ((closedPieceAmbientMap Gamma F z) ⁻¹'
      actualRemovedCollars Gamma F b) :=
    (actualRemovedCollars_open Gamma F b).measurableSet.preimage
      (closedPieceAmbientMap_continuous Gamma F z).measurable
  have he := measure_add_measure_compl (μ := mu) hm
  rw [← he, add_comm]
  exact add_le_add_right
    (actual_piece_removed_area_le_boundary_count Gamma F hs hd z hz b hb hsmall) _

end WP.V5.Stage1.FermiCollar
