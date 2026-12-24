import Papers.WP.Proof.Local.GenuineCutModuli.ActualChildCoordinateProductReadout
import Papers.WP.Proof.Local.GenuineCutModuli.ActualMarkedChildCoordinateReadout

/-! The measured product chart reconstructs the same original marked
child readout used in the pointwise original window identification. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Function MeasureTheory
open scoped MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (J : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))

local notation "Z" => CutFNPositiveChildren D
local notation "Y" => PositiveLengths r × ((Fin r → ℝ) × Z)
local notation "ν" => Measure.pi (fun c : Fin D.components => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c))

local notation "kept" slot:max i:max => (slot).symm (Sum.inl i)
local notation "internal" slot:max c:max i:max => (slot).symm (Sum.inr ⟨c,i⟩)
local notation "L" E:max U:max p:max => (U ((E).symm p)).1
local notation "read" E:max U:max p:max => actualMarkedChildCoordinates W₀ J D st (U ((E).symm p))

/-- The measured product chart contains the prescribed marked
restriction at each original point and the unchanged retained twists. -/
theorem exists_actual_measured_child_chart
    {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (E : M ≃ᵐ PositiveFNDomain g n) (hE : MeasurePreserving E μ (positiveCoordinateMeasure g n))
    (slot : Fin (pantsDimension g n) ≃ Fin r ⊕ CutFNChildSlot D)
    (U : M → MarkedParameters W₀ D st) (hU : Measurable U)
    (hLength : ∀ (p : PositiveFNDomain g n) i, (L E U p).val i = p.val.1 (kept slot i))
    (hInternalLength : ∀ (p : PositiveFNDomain g n) c i, ((read E U p) c).val.1 i = p.val.1 (internal slot c i))
    (sign : CutFNChildSlot D → ℝ) (hSign : ∀ i, sign i = 1 ∨ sign i = -1)
    (hRetained : ∀ (p : PositiveFNDomain g n) i t, read E U (borderedFNTwistCoordinate (kept slot i) p t) = read E U p)
    (hOwn : ∀ (p : PositiveFNDomain g n) c i t, (read E U (borderedFNTwistCoordinate (internal slot c i) p t)) c =
      borderedFNTwistCoordinate i ((read E U p) c) (sign ⟨c,i⟩*t))
    (hOther : ∀ (p : PositiveFNDomain g n) c i t d, d ≠ c → (read E U (borderedFNTwistCoordinate (internal slot c i) p t)) d = (read E U p) d) :
    ∃ C : M ≃ᵐ Y, MeasurePreserving C μ (positiveLengthMeasure.prod (volume.prod ν)) ∧
      (∀ p, (C p).1 = (U p).1) ∧
      (∀ p i, (C p).2.1 i = (E p).val.2 (kept slot i)) ∧
      (∀ p, (C p).2.2 = actualMarkedChildCoordinates W₀ J D st (U p)) ∧
      ∀ p, U p = markedCutOfJointCoordinates W₀ J D st (C p).1 (C p).2.2 := by
  let x (p : PositiveFNDomain g n) := L E U p
  let z (p : PositiveFNDomain g n) := read E U p
  have hu := hU.comp E.symm.measurable
  have hx : Measurable x := (measurable_markedParameters_lengths W₀ D st).comp hu
  have hz : Measurable z := (measurable_actualMarkedChildCoordinates W₀ J D st).comp hu
  obtain ⟨C,hChart,hMeasure⟩ := exists_actual_child_coordinate_product_readout D slot x z hx hz
    hLength hInternalLength sign hSign hRetained hOwn hOther
  let e : M ≃ᵐ Y := E.trans C
  have hApply (p : M) : e p = ((U p).1,(fun i => (E p).val.2 (kept slot i),
      actualMarkedChildCoordinates W₀ J D st (U p))) := by
    change C (E p) = _
    rw [congrFun hChart (E p)]
    change ((U (E.symm (E p))).1, (fun i => (E p).val.2 (kept slot i),
      actualMarkedChildCoordinates W₀ J D st (U (E.symm (E p))))) = _
    rw [E.symm_apply_apply]
  refine ⟨e,hMeasure.comp hE,fun p => congrArg Prod.fst (hApply p),fun p i => ?_,
    fun p => congrArg (fun z : Y => z.2.2) (hApply p),fun p => ?_⟩
  · exact congrArg (fun z : Y => z.2.1 i) (hApply p)
  · rw [hApply]
    exact (markedCutOfJointCoordinates_actualMarkedChildCoordinates W₀ J D st (U p)).symm

end WP.V5.GenuineChildCut
