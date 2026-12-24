import Papers.WP.Proof.Local.GenuineCutModuli.AdaptedPhysicalTwistChart
import Papers.WP.Proof.Local.GenuineCutModuli.PositiveCutFNCoordinateProduct

/-! The Borel geometric readout with signed physical FN covariance
transports the actual full parent marked measure to the cut product. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory

namespace WP.V5.GenuineChildCut

open WP.V5.BoundaryRelabelProposal

open WP.External WP.V5.Local.FN WP.V5.Local.Statements

variable {g n r : ℕ} (D : MulticurveCutData n r)

local notation "X" => PositiveFNDomain g n
local notation "Y" => PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D)
local notation "ν" => Measure.pi (fun c : Fin D.components => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c))
local notation "υ" => (volume : Measure (Fin r → ℝ)).prod ν

/-- The actual signed physical readout is a measure-preserving chart in
the full marked coordinates, with the original length and twist measures. -/
theorem exists_measurePreserving_cut_product_chart {M : Type*} [MeasurableSpace M]
    (μ : Measure M) (A : M ≃ᵐ X) (hA : MeasurePreserving A μ (positiveCoordinateMeasure g n))
    (slot : Fin (pantsDimension g n) ≃ Fin r ⊕ CutFNChildSlot D)
    (f : M → Y) (hf : Measurable f)
    (sgn : Fin (pantsDimension g n) → ℝ) (hSign : ∀ i, sgn i = 1 ∨ sgn i = -1)
    (hLen : ∀ p, ((cutFNPositiveCoordinates D slot).symm (f (A.symm p))).val.1 = p.val.1)
    (hTwist : let q := (cutFNPositiveCoordinates D slot).symm ∘ f ∘ A.symm
      ∀ p i t, q (borderedFNTwistCoordinate i p t) = borderedFNTwistCoordinate i (q p) (sgn i*t)) :
    ∃ P : M ≃ᵐ Y, (P : M → Y) = f ∧ MeasurePreserving P μ (positiveLengthMeasure.prod υ) := by
  let J := cutFNPositiveCoordinates D slot
  let q : X → X := J.symm ∘ f ∘ A.symm
  have hq : Measurable q := J.symm.measurable.comp (hf.comp A.symm.measurable)
  obtain ⟨E,hE,hEM⟩ := exists_measured_adapted_signed_physical_twist_chart q hq sgn hSign hLen hTwist
  refine ⟨A.trans (E.trans J),funext (fun p => ?_),?_⟩
  · change J (E (A p)) = f p
    rw [show E (A p) = J.symm (f (A.symm (A p))) from congrFun hE (A p),
      A.symm_apply_apply,J.apply_symm_apply]
  · exact (cutFNPositiveCoordinates_measurePreserving D slot).comp (hEM.comp hA)

end WP.V5.GenuineChildCut
