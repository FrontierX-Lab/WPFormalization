import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOffspringCharacteristic
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.MarkedBlackRootSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.ZeroOffspringWeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeQ.Cells
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Two adjacent positive atoms of the original Budd–Curien ordinary law. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open WP.V5.Brownian.BC.Geometry Common
open VertexRoot hiding halfType
open ComponentPruning ComponentPatch ComponentCuts CyclicReroot FixedCutProduct
open WP.V5.Brownian.BC.CutRootComparison

private def oneCubicWithRedLeft : PatchShape :=
  ⟨.node () .nil .nil, some (Sum.inr (Sum.inl ()))⟩

private def oneCubicBlackCell : Set (Coordinates oneCubicWithRedLeft.shape) :=
  {x | Real.pi / 2 < (firstAngles .nil .nil x).1 ∧
    (firstAngles .nil .nil x).1 < 3 * Real.pi / 5 ∧
    Real.pi / 5 < (firstAngles .nil .nil x).2 ∧
    (firstAngles .nil .nil x).2 < Real.pi / 4}

private theorem oneCubicBlackCell_subset :
    oneCubicBlackCell ⊆ {x | BlobPatchCell oneCubicWithRedLeft x} := by
  intro x hx
  let ab := firstAngles .nil .nil x
  change Real.pi / 2 < ab.1 ∧ ab.1 < 3 * Real.pi / 5 ∧
    Real.pi / 5 < ab.2 ∧ ab.2 < Real.pi / 4 at hx
  have hπ := Real.pi_pos
  have hStrict : StrictAdmissible halfType.val oneCubicWithRedLeft.shape x := by
    change 0 ≤ Real.pi/2 ∧ Real.pi/2 < Real.pi ∧
      0 < ab.1 ∧ 0 < ab.2 ∧ Real.pi/2 < ab.1+ab.2 ∧ ab.1+ab.2 < Real.pi ∧
      (0 ≤ ab.1 ∧ ab.1 < Real.pi) ∧ (0 ≤ ab.2 ∧ ab.2 < Real.pi)
    exact ⟨by linarith, by linarith, by linarith [hx.1], by linarith [hx.2.2.1],
      by linarith [hx.1, hx.2.2.1], by linarith [hx.2.1, hx.2.2.2],
      ⟨by linarith [hx.1], by linarith [hx.2.1]⟩,
      ⟨by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩⟩
  let t := decode oneCubicWithRedLeft.shape x
  have hPack : packAngleTree t = (⟨oneCubicWithRedLeft.shape, x⟩ : FiniteTree) :=
    pack_decode _ _
  have hTree : t = .node ab .nil .nil := rfl
  have hCutLeft : ¬ cutAt ab.1 .nil := fun h => (not_le_of_gt hx.1) h.1
  have hCutRight : cutAt ab.2 .nil := ⟨by linarith [hx.2.2.2], trivial⟩
  have hCrop : crop t = .cubic ab .redLeaf (.blackLeaf .nil) := by
    rw [hTree]
    simp [crop, hCutLeft, hCutRight]
  have hPatch := ordinaryHalfBlobPatchCell_crop t (by rw [hPack]; exact hStrict)
  have hCell : (⟨(candidatePatch (crop t) false).shape,
      candidateAngles (crop t) false⟩ : FiniteTree) = packAngleTree t := by
    rw [candidate_cell_exact, hCrop, hTree]
    rfl
  have hShape : candidatePatch (crop t) false = oneCubicWithRedLeft := by
    rw [hCrop]
    rfl
  have hAngle : HEq (candidateAngles (crop t) false) x :=
    (Sigma.mk.inj_iff.mp (hCell.trans hPack)).2
  have hSeed : (⟨candidatePatch (crop t) false, candidateAngles (crop t) false⟩ : RootBlobSeed) =
      ⟨oneCubicWithRedLeft, x⟩ := Sigma.ext hShape hAngle
  exact (congrArg (fun q : RootBlobSeed => BlobPatchCell q.1 q.2) hSeed).mp hPatch

private theorem oneCubicWithRedLeft_volume_pos :
    0 < patchAngularVolume oneCubicWithRedLeft := by
  have hContinuous : Continuous (firstAngles (.nil : Shape) (.nil : Shape)) :=
    continuous_apply _
  have hOpen : IsOpen oneCubicBlackCell :=
    (isOpen_lt continuous_const hContinuous.fst).inter
      ((isOpen_lt hContinuous.fst continuous_const).inter
        ((isOpen_lt continuous_const hContinuous.snd).inter
          (isOpen_lt hContinuous.snd continuous_const)))
  have hNonempty : oneCubicBlackCell.Nonempty := by
    refine ⟨fun _ => (11 * Real.pi / 20, 9 * Real.pi / 40), ?_⟩
    change Real.pi/2 < 11*Real.pi/20 ∧ 11*Real.pi/20 < 3*Real.pi/5 ∧
      Real.pi/5 < 9*Real.pi/40 ∧ 9*Real.pi/40 < Real.pi/4
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos],
      by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  let μ := angleVolume oneCubicWithRedLeft.shape
  let _ : μ.IsOpenPosMeasure := by unfold μ angleVolume; infer_instance
  have h := hOpen.measure_pos μ hNonempty
  rw [patchAngularVolume, patchCellMeasure, Measure.restrict_apply_univ]
  exact h.trans_le (measure_mono oneCubicBlackCell_subset)

/-- The ordinary offspring law gives positive mass to zero children. -/
theorem original_zero_offspring_weight_pos : 0 < rawOffspringWeight 0 := by
  rw [original_zero_offspring_weight]
  have hXi : 0 < xiCrit := by rw [← legacy_xi]; exact WP.V5.BC.criticalXi_pos
  have hQ := NativeQ.ordinaryQ_pos
  positivity

/-- The ordinary offspring law gives positive mass to one child, by a real
open angular cell whose original one-vertex crop has exactly two black ports. -/
theorem original_one_offspring_weight_pos : 0 < rawOffspringWeight 1 := by
  classical
  let p := oneCubicWithRedLeft
  have hRed : redBit p = 1 := rfl
  have hDegree : VertexRoot.totalDegree p = 3 := by
    rw [VertexRoot.totalDegree, leafIndex_card]
    rfl
  have hK : blackPorts p = 2 := by
    have h := blackPorts_redBit p
    omega
  have hRoot : ¬ RootPortRed p := by simp [p, oneCubicWithRedLeft, RootPortRed]
  have hPositive : 0 < rawBlobCoefficient 1 2 := by
    rw [rawBlobCoefficient_eq_native]
    refine oneCubicWithRedLeft_volume_pos.trans_le ?_
    have hSelected : blackPorts p = 2 ∧ redBit p = 1 ∧ ¬ RootPortRed p := ⟨hK, hRed, hRoot⟩
    have hLower := ENNReal.le_tsum (f := fun q : PatchShape =>
      if blackPorts q = 2 ∧ redBit q = 1 ∧ ¬ RootPortRed q then patchAngularVolume q else 0) p
    rwa [ite_eq_left hSelected] at hLower
  have hXi : 0 < xiCrit := by rw [← legacy_xi]; exact WP.V5.BC.criticalXi_pos
  unfold rawOffspringWeight
  have hQ := NativeQ.ordinaryQ_pos
  positivity

/-- The literal walk has a strictly positive Gaussian damping constant on
its entire fundamental Fourier interval. -/
theorem actualBCOffspring_characteristic_gaussian_damping :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ Real.pi →
      ‖integerBridgeCharacteristic actualBCOffspringIncrement t‖ ≤ Real.exp (-c * t^2) := by
  let a := (rawOffspringWeight 0).toReal
  let b := (rawOffspringWeight 1).toReal
  have hFinite (k : ℕ) : rawOffspringWeight k ≠ ∞ :=
    ENNReal.ne_top_of_tsum_ne_top (by rw [original_unmarked_offspring_total_one]; simp) k
  have ha : 0 < a := ENNReal.toReal_pos original_zero_offspring_weight_pos.ne' (hFinite 0)
  have hb : 0 < b := ENNReal.toReal_pos original_one_offspring_weight_pos.ne' (hFinite 1)
  refine ⟨a * b * (2 / Real.pi ^ 2), by positivity, ?_⟩
  intro t ht
  apply (actualBCOffspring_characteristic_norm_le t).trans
  apply Real.exp_le_exp.mpr
  have hCos := Real.cos_le_one_sub_mul_cos_sq ht
  have h := mul_le_mul_of_nonneg_left hCos (mul_nonneg ha.le hb.le)
  linarith

end WP.V5.Brownian.BC.OrdinaryOffspring
