import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedCoefficients
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.MarkedBlackRootSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlobNilCells
import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeQ.Cells

/-! The actual joint offspring/leaf mark law has three positive atoms whose
increment differences generate the whole two-dimensional lattice. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open WP.V5.Brownian.BC.Geometry Common
open VertexRoot hiding halfType
open ComponentPruning ComponentPatch ComponentCuts CyclicReroot FixedCutProduct

private def oneCubicMarkedPatch (red : Bool) : PatchShape :=
  ⟨.node () .nil .nil, if red then some (Sum.inr (Sum.inl ())) else none⟩

private def markedBoxLeftLow (red : Bool) : ℝ := if red then Real.pi / 2 else Real.pi / 3

private def markedBoxLeftHigh (red : Bool) : ℝ := if red then 3 * Real.pi / 5 else 3 * Real.pi / 8

private def oneCubicMarkedBox (red : Bool) : Set (Coordinates (oneCubicMarkedPatch red).shape) :=
  {x | markedBoxLeftLow red < (firstAngles .nil .nil x).1 ∧
    (firstAngles .nil .nil x).1 < markedBoxLeftHigh red ∧
    Real.pi / 5 < (firstAngles .nil .nil x).2 ∧ (firstAngles .nil .nil x).2 < Real.pi / 4}

private theorem oneCubicMarkedBox_subset (red : Bool) :
    oneCubicMarkedBox red ⊆ {x | BlobPatchCell (oneCubicMarkedPatch red) x} := by
  intro x hx
  let ab := firstAngles .nil .nil x
  change markedBoxLeftLow red < ab.1 ∧ ab.1 < markedBoxLeftHigh red ∧
    Real.pi / 5 < ab.2 ∧ ab.2 < Real.pi / 4 at hx
  have hπ := Real.pi_pos
  have hStrict : StrictAdmissible halfType.val (oneCubicMarkedPatch red).shape x := by
    change 0 ≤ Real.pi / 2 ∧ Real.pi / 2 < Real.pi ∧
      0 < ab.1 ∧ 0 < ab.2 ∧ Real.pi / 2 < ab.1 + ab.2 ∧ ab.1 + ab.2 < Real.pi ∧
      (0 ≤ ab.1 ∧ ab.1 < Real.pi) ∧ (0 ≤ ab.2 ∧ ab.2 < Real.pi)
    cases red <;> simp only [markedBoxLeftLow, markedBoxLeftHigh, Bool.false_eq_true,
        ↓reduceIte] at hx <;>
      exact ⟨by linarith, by linarith, by linarith [hx.1], by linarith [hx.2.2.1],
        by linarith [hx.1, hx.2.2.1], by linarith [hx.2.1, hx.2.2.2],
        ⟨by linarith [hx.1], by linarith [hx.2.1]⟩,
        ⟨by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩⟩
  let t := decode (oneCubicMarkedPatch red).shape x
  have hPack : packAngleTree t = (⟨(oneCubicMarkedPatch red).shape, x⟩ : FiniteTree) :=
    pack_decode _ _
  have hTree : t = .node ab .nil .nil := rfl
  have hCutRight : cutAt ab.2 .nil := ⟨by linarith [hx.2.2.2], trivial⟩
  have hCrop : crop t = .cubic ab
      (if red then .redLeaf else .blackLeaf .nil) (.blackLeaf .nil) := by
    cases red with
    | false =>
      have hLeft : ab.1 < 3 * Real.pi / 8 := hx.2.1
      have hCutLeft : cutAt ab.1 .nil := ⟨by linarith, trivial⟩
      rw [hTree]
      simp [crop, hCutLeft, hCutRight]
    | true =>
      have hLeft : Real.pi / 2 < ab.1 := hx.1
      have hCutLeft : ¬ cutAt ab.1 .nil := fun h => (not_le_of_gt hLeft) h.1
      rw [hTree]
      simp [crop, hCutLeft, hCutRight]
  have hPatch := ordinaryHalfBlobPatchCell_crop t (by rw [hPack]; exact hStrict)
  have hCell : (⟨(candidatePatch (crop t) false).shape,
      candidateAngles (crop t) false⟩ : FiniteTree) = packAngleTree t := by
    rw [candidate_cell_exact, hCrop, hTree]
    cases red <;> rfl
  have hShape : candidatePatch (crop t) false = oneCubicMarkedPatch red := by
    rw [hCrop]
    cases red <;> rfl
  have hAngle : HEq (candidateAngles (crop t) false) x :=
    (Sigma.mk.inj_iff.mp (hCell.trans hPack)).2
  have hSeed : (⟨candidatePatch (crop t) false, candidateAngles (crop t) false⟩ : RootBlobSeed) =
      ⟨oneCubicMarkedPatch red, x⟩ := Sigma.ext hShape hAngle
  exact (congrArg (fun q : RootBlobSeed => BlobPatchCell q.1 q.2) hSeed).mp hPatch

private theorem oneCubicMarkedPatch_volume_pos (red : Bool) :
    0 < patchAngularVolume (oneCubicMarkedPatch red) := by
  have hContinuous : Continuous (firstAngles (.nil : Shape) (.nil : Shape)) := continuous_apply _
  have hOpen : IsOpen (oneCubicMarkedBox red) :=
    (isOpen_lt continuous_const hContinuous.fst).inter
      ((isOpen_lt hContinuous.fst continuous_const).inter
        ((isOpen_lt continuous_const hContinuous.snd).inter
          (isOpen_lt hContinuous.snd continuous_const)))
  have hNonempty : (oneCubicMarkedBox red).Nonempty := by
    refine ⟨fun _ => ((markedBoxLeftLow red + markedBoxLeftHigh red) / 2, 9 * Real.pi / 40), ?_⟩
    change markedBoxLeftLow red < (markedBoxLeftLow red + markedBoxLeftHigh red) / 2 ∧
      (markedBoxLeftLow red + markedBoxLeftHigh red) / 2 < markedBoxLeftHigh red ∧
      Real.pi / 5 < 9 * Real.pi / 40 ∧ 9 * Real.pi / 40 < Real.pi / 4
    cases red <;>
      simp only [markedBoxLeftLow, markedBoxLeftHigh, Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos],
        by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  let μ := angleVolume (oneCubicMarkedPatch red).shape
  let _ : μ.IsOpenPosMeasure := by unfold μ angleVolume; infer_instance
  have h := hOpen.measure_pos μ hNonempty
  rw [patchAngularVolume, patchCellMeasure, Measure.restrict_apply_univ]
  exact h.trans_le (measure_mono (oneCubicMarkedBox_subset red))

private theorem coefficient_pos_of_actual_patch (p : PatchShape) (hRoot : ¬ RootPortRed p)
    (hVolume : 0 < patchAngularVolume p) : 0 < rawBlobCoefficient (redBit p) (blackPorts p) := by
  classical
  rw [rawBlobCoefficient_eq_native]
  refine hVolume.trans_le ?_
  have hLower := ENNReal.le_tsum (f := fun q : PatchShape =>
    if blackPorts q = blackPorts p ∧ redBit q = redBit p ∧ ¬ RootPortRed q then
      patchAngularVolume q else 0) p
  rwa [ite_eq_left ⟨rfl, rfl, hRoot⟩] at hLower

private theorem markedWeight_pos_of_coefficient {k e : ℕ} (h : 0 < rawBlobCoefficient e (k + 1)) :
    0 < ordinaryMarkedOffspringWeight (k, e) := by
  rw [ordinaryMarkedOffspringWeight_eq_color_coefficient]
  have hXi : 0 < xiCrit := by rw [← legacy_xi]; exact WP.V5.BC.criticalXi_pos
  have hQ := NativeQ.ordinaryQ_pos
  positivity

/-- The original terminal red leaf has positive joint mass. -/
theorem ordinaryMarkedOffspringWeight_zero_one_pos : 0 < ordinaryMarkedOffspringWeight (0, 1) := by
  let p : PatchShape := ⟨.nil, some (Sum.inr ())⟩
  have hTotal : VertexRoot.totalDegree p = 2 := by
    rw [VertexRoot.totalDegree, leafIndex_card]
    rfl
  have hRed : redBit p = 1 := rfl
  have hPorts := blackPorts_redBit p
  have hBlack : blackPorts p = 0 + 1 := by omega
  have hRoot : ¬ RootPortRed p := by simp [p, RootPortRed]
  have hVolume : 0 < patchAngularVolume p := by
    change 0 < patchAngularVolume ⟨.nil, some (Sum.inr ())⟩
    rw [trivial_red_blob_volume]
    exact zero_lt_one
  apply markedWeight_pos_of_coefficient
  rw [← hBlack, ← hRed]
  exact coefficient_pos_of_actual_patch p hRoot hVolume

private theorem oneCubicMarkedPatch_coefficient_pos (red : Bool) :
    0 < rawBlobCoefficient (if red then 1 else 0) (if red then 2 else 3) := by
  let p := oneCubicMarkedPatch red
  have hTotal : VertexRoot.totalDegree p = 3 := by
    rw [VertexRoot.totalDegree, leafIndex_card]
    rfl
  have hRed : redBit p = if red then 1 else 0 := by cases red <;> rfl
  have hPorts := blackPorts_redBit p
  have hBlack : blackPorts p = if red then 2 else 3 := by cases red <;> simp_all
  have hRoot : ¬ RootPortRed p := by cases red <;> simp [p, oneCubicMarkedPatch, RootPortRed]
  rw [← hBlack, ← hRed]
  exact coefficient_pos_of_actual_patch p hRoot (oneCubicMarkedPatch_volume_pos red)

/-- A single retained cubic with one outgoing red vertex and one cut child
has strictly positive original joint mass. -/
theorem ordinaryMarkedOffspringWeight_one_one_pos : 0 < ordinaryMarkedOffspringWeight (1, 1) :=
  markedWeight_pos_of_coefficient (oneCubicMarkedPatch_coefficient_pos true)

/-- A single retained cubic with two cut children and no red vertex has
strictly positive original joint mass. -/
theorem ordinaryMarkedOffspringWeight_two_zero_pos : 0 < ordinaryMarkedOffspringWeight (2, 0) :=
  markedWeight_pos_of_coefficient (oneCubicMarkedPatch_coefficient_pos false)

/-- The positive atoms of the original marked increment law are not
concentrated on any proper real affine line. -/
theorem actualBCMarkedOffspring_linear_ae_eq_const (r s c : ℝ)
    (h : ∀ᵐ m ∂actualBCMarkedOffspring,
      r * ((m.1 : ℝ) - 1) + s * (m.2 : ℝ) = c) : r = 0 ∧ s = 0 ∧ c = 0 := by
  have hAtom (k e : ℕ) (hPos : 0 < ordinaryMarkedOffspringWeight (k, e)) :
      r * ((k : ℝ) - 1) + s * (e : ℝ) = c := by
    by_contra hNot
    have hSub : ({(k, e)} : Set (ℕ × ℕ)) ⊆
        {m | ¬ r * ((m.1 : ℝ) - 1) + s * (m.2 : ℝ) = c} :=
      singleton_subset_iff.mpr hNot
    have hZero := measure_mono_null hSub (ae_iff.mp h)
    rw [actualBCMarkedOffspring_atom] at hZero
    exact hPos.ne' hZero
  have h₀ := hAtom 0 1 ordinaryMarkedOffspringWeight_zero_one_pos
  have h₁ := hAtom 1 1 ordinaryMarkedOffspringWeight_one_one_pos
  have h₂ := hAtom 2 0 ordinaryMarkedOffspringWeight_two_zero_pos
  norm_num at h₀ h₁ h₂
  exact ⟨by linarith, by linarith, by linarith⟩

end WP.V5.Brownian.BC.OrdinaryOffspring
