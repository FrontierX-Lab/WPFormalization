import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftPatch

/-! One genuine positive-volume black comb provides an exponential lower
bound for the native degree mass, with no asymptotic coefficient input. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot ComponentPruning ComponentPatch TerminalPort
open WP.V5.Brownian.BC.Geometry
open WP.V5.BC (combShape combShape_numLeaves splitBranch)

private def internalCombAngleBox : Set (ℝ × ℝ) :=
  Ioo (3 * Real.pi / 5) (5 * Real.pi / 8) ×ˢ Ioo (Real.pi / 5) (Real.pi / 4)

private def terminalCombAngleBox : Set (ℝ × ℝ) :=
  Ioo (Real.pi / 3) (3 * Real.pi / 8) ×ˢ Ioo (Real.pi / 3) (3 * Real.pi / 8)

private def blackCombBox : (n : ℕ) → Set (Coordinates (combShape (n + 1)))
  | 0 => splitBranch .nil .nil ⁻¹' (terminalCombAngleBox ×ˢ univ ×ˢ univ)
  | n + 1 => splitBranch (combShape (n + 1)) .nil ⁻¹'
      (internalCombAngleBox ×ˢ blackCombBox n ×ˢ univ)

private theorem measurableSet_blackCombBox (n : ℕ) : MeasurableSet (blackCombBox n) := by
  induction n with
  | zero =>
    exact ((measurableSet_Ioo.prod measurableSet_Ioo).prod
      (MeasurableSet.univ.prod MeasurableSet.univ)).preimage (splitBranch .nil .nil).measurable
  | succ n ih =>
    exact ((measurableSet_Ioo.prod measurableSet_Ioo).prod (ih.prod MeasurableSet.univ)).preimage
      (splitBranch _ .nil).measurable

private theorem original_blackCombBox_strict_crop (n : ℕ) (x : Coordinates (combShape (n + 1)))
    (hx : x ∈ blackCombBox n) :
    (∀ θ ∈ Icc (0 : ℝ) (5 * Real.pi / 8), StrictAdmissible θ (combShape (n + 1)) x) ∧
      crop (decode (combShape (n + 1)) x) =
        fillPatchLeaves (combShape (n + 1)) x none (fun _ => .nil) := by
  induction n with
  | zero =>
    let p := firstAngles .nil .nil x
    have hp : p ∈ terminalCombAngleBox := by
      have h : splitBranch .nil .nil x ∈ terminalCombAngleBox ×ˢ univ ×ˢ univ := hx
      rw [WP.V5.BC.splitBranch_apply] at h
      exact h.1
    have hp₁ := hp.1
    have hp₂ := hp.2
    have hπ := Real.pi_pos
    refine ⟨?_,?_⟩
    · intro θ hθ
      change 0 ≤ θ ∧ θ < Real.pi ∧ 0 < p.1 ∧ 0 < p.2 ∧ θ < p.1 + p.2 ∧
        p.1 + p.2 < Real.pi ∧ (0 ≤ p.1 ∧ p.1 < Real.pi) ∧ (0 ≤ p.2 ∧ p.2 < Real.pi)
      exact ⟨hθ.1,by linarith [hθ.2],by linarith [hp₁.1],by linarith [hp₂.1],
        by linarith [hθ.2,hp₁.1,hp₂.1],by linarith [hp₁.2,hp₂.2],
        ⟨by linarith [hp₁.1],by linarith [hp₁.2]⟩,⟨by linarith [hp₂.1],by linarith [hp₂.2]⟩⟩
    · have hL : cutAt p.1 .nil := ⟨by linarith [hp₁.2],trivial⟩
      have hR : cutAt p.2 .nil := ⟨by linarith [hp₂.2],trivial⟩
      change crop (.node p .nil .nil) = .cubic p (.blackLeaf .nil) (.blackLeaf .nil)
      simp only [crop,hL,hR,↓reduceIte]
  | succ n ih =>
    let l := combShape (n + 1)
    let p := firstAngles l .nil x
    let y := leftCoordinates l .nil x
    have h : splitBranch l .nil x ∈ internalCombAngleBox ×ˢ blackCombBox n ×ˢ univ := hx
    rw [WP.V5.BC.splitBranch_apply] at h
    have hp₁ : p.1 ∈ Ioo (3 * Real.pi / 5) (5 * Real.pi / 8) := h.1.1
    have hp₂ : p.2 ∈ Ioo (Real.pi / 5) (Real.pi / 4) := h.1.2
    obtain ⟨hStrict,hCrop⟩ := ih y h.2.1
    have hπ := Real.pi_pos
    refine ⟨?_,?_⟩
    · intro θ hθ
      change 0 ≤ θ ∧ θ < Real.pi ∧ 0 < p.1 ∧ 0 < p.2 ∧ θ < p.1 + p.2 ∧
        p.1 + p.2 < Real.pi ∧ StrictAdmissible p.1 l y ∧ (0 ≤ p.2 ∧ p.2 < Real.pi)
      exact ⟨hθ.1,by linarith [hθ.2],by linarith [hp₁.1],by linarith [hp₂.1],
        by linarith [hθ.2,hp₁.1,hp₂.1],by linarith [hp₁.2,hp₂.2],
        hStrict _ ⟨by linarith [hp₁.1],hp₁.2.le⟩,⟨by linarith [hp₂.1],by linarith [hp₂.2]⟩⟩
    · have hL : ¬ cutAt p.1 (decode l y) := fun hc => by linarith [hp₁.1,hc.1]
      have hR : cutAt p.2 .nil := ⟨by linarith [hp₂.2],trivial⟩
      change crop (.node p (decode l y) .nil) =
        .cubic p (fillPatchLeaves l y none (fun _ => .nil)) (.blackLeaf .nil)
      simp only [crop,hL,hR,↓reduceIte]
      exact congrArg (fun t => CroppedTree.cubic p t (.blackLeaf .nil)) hCrop

private theorem original_blackCombBox_subset (n : ℕ) :
    blackCombBox n ⊆ {x | BlobPatchCell ⟨combShape (n + 1),none⟩ x} := by
  intro x hx
  let s := combShape (n + 1)
  obtain ⟨hStrict,hCrop⟩ := original_blackCombBox_strict_crop n x hx
  have hp : StrictAdmissible (Real.pi / 2) s x :=
    hStrict _ ⟨by positivity,by linarith [Real.pi_pos]⟩
  have hCell := ordinaryHalfBlobPatchCell_crop (decode s x) (by rwa [pack_decode])
  have hData := cropData_fillPatchLeaves s x none (fun _ => .nil)
  have hSeed := congrArg (fun z : Σ q : Shape, Coordinates q × Option (LeafNodeIndex q) =>
    (⟨⟨z.1,z.2.2.map Sum.inr⟩,z.2.1⟩ : RootBlobSeed)) hData
  rw [← hCrop] at hSeed
  exact (congrArg (fun d : RootBlobSeed => BlobPatchCell d.1 d.2) hSeed).mp hCell

private theorem splitBranch_prod_box_volume (l r : Shape) (A : Set (ℝ × ℝ))
    (B : Set (Coordinates l)) (C : Set (Coordinates r)) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    angleVolume (.node () l r) (splitBranch l r ⁻¹' (A ×ˢ B ×ˢ C)) =
      volume A * (angleVolume l B * angleVolume r C) := by
  change WP.V5.BC.angleVolume (.node () l r) _ = _
  rw [← Measure.map_apply (splitBranch l r).measurable (hA.prod (hB.prod hC)),
    (WP.V5.BC.measurePreserving_splitBranch l r).map_eq,Measure.prod_prod,Measure.prod_prod]
  rfl

private theorem angleVolume_emptyComb : angleVolume (.nil : Shape) univ = 1 := by
  change (Measure.pi (fun _ : Fin 0 => (volume : Measure (ℝ × ℝ)))) univ = 1
  rw [Measure.pi_univ]
  simp

private theorem blackCombBox_volume (n : ℕ) :
    angleVolume (combShape (n + 1)) (blackCombBox n) =
      volume terminalCombAngleBox * (volume internalCombAngleBox) ^ n := by
  induction n with
  | zero =>
    change angleVolume (.node () .nil .nil)
      (splitBranch .nil .nil ⁻¹' (terminalCombAngleBox ×ˢ univ ×ˢ univ)) = _
    rw [splitBranch_prod_box_volume .nil .nil terminalCombAngleBox univ univ
      (measurableSet_Ioo.prod measurableSet_Ioo) MeasurableSet.univ MeasurableSet.univ,
      angleVolume_emptyComb, pow_zero, mul_one, mul_one]
  | succ n ih =>
    change angleVolume (.node () (combShape (n + 1)) .nil)
      (splitBranch (combShape (n + 1)) .nil ⁻¹'
        (internalCombAngleBox ×ˢ blackCombBox n ×ˢ univ)) = _
    rw [splitBranch_prod_box_volume (combShape (n + 1)) .nil internalCombAngleBox
      (blackCombBox n) univ (measurableSet_Ioo.prod measurableSet_Ioo)
      (measurableSet_blackCombBox n) MeasurableSet.univ,
      angleVolume_emptyComb, mul_one, ih, pow_succ]
    ac_rfl

/-- The original black root's degree law has an explicit exponential lower
bound at every degree at least three, by the unmarked black comb cell. -/
theorem ordinaryBlackDegree_exponential_lower :
    ∃ a c : ℝ≥0∞, 0 < a ∧ a ≠ ∞ ∧ 0 < c ∧ c ≠ ∞ ∧ ∀ n : ℕ,
      a * c ^ n ≤ rootPatchMeasure (colorDegreeSet 0 (n + 3)) := by
  let A : ℝ≥0∞ := volume internalCombAngleBox
  let B : ℝ≥0∞ := volume terminalCombAngleBox
  have hA : A = ENNReal.ofReal (5 * Real.pi / 8 - 3 * Real.pi / 5) *
      ENNReal.ofReal (Real.pi / 4 - Real.pi / 5) := by
    rw [show A = volume internalCombAngleBox from rfl,internalCombAngleBox,Measure.volume_eq_prod,
      Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo]
  have hB : B = ENNReal.ofReal (3 * Real.pi / 8 - Real.pi / 3) ^ 2 := by
    rw [show B = volume terminalCombAngleBox from rfl,terminalCombAngleBox,Measure.volume_eq_prod,
      Measure.prod_prod,Real.volume_Ioo,pow_two]
  let Q := ENNReal.ofReal ordinaryQ
  have hQ : 0 < Q := ENNReal.ofReal_pos.mpr NativeQ.ordinaryQ_pos
  have hπ := Real.pi_pos
  have hA0 : 0 < A := by
    rw [hA]
    exact pos_iff_ne_zero.mpr (mul_ne_zero
      (ENNReal.ofReal_pos.mpr (by linarith)).ne' (ENNReal.ofReal_pos.mpr (by linarith)).ne')
  have hB0 : 0 < B := by
    rw [hB]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by linarith)).ne')
  have hAFin : A ≠ ∞ := by
    rw [hA]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hBFin : B ≠ ∞ := by
    rw [hB,pow_two]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨B * Q,A * Q,pos_iff_ne_zero.mpr (mul_ne_zero hB0.ne' hQ.ne'),
    ENNReal.mul_ne_top hBFin ENNReal.ofReal_ne_top,
    pos_iff_ne_zero.mpr (mul_ne_zero hA0.ne' hQ.ne'),
    ENNReal.mul_ne_top hAFin ENNReal.ofReal_ne_top,?_⟩
  intro n
  let p : PatchShape := ⟨combShape (n + 1),none⟩
  have hShape : VertexRoot.totalDegree p = n + 3 := by
    rw [VertexRoot.totalDegree,leafIndex_card]
    change (combShape (n + 1)).numLeaves + 1 = _
    rw [combShape_numLeaves]
  have hRed : redBit p = 0 := rfl
  have hBlack := blackPorts_redBit p
  rw [hShape,hRed,add_zero] at hBlack
  have hPatch : patchWeight p = Q ^ (n + 1) := by
    unfold patchWeight
    rw [hRed,hBlack,pow_zero,one_mul]
    have hcn : ((n + 3 : ℕ) : ℤ) - 2 = (n + 1 : ℕ) := by omega
    rw [hcn,zpow_natCast,ENNReal.ofReal_pow (le_of_lt NativeQ.ordinaryQ_pos)]
  have hVol : B * A ^ n ≤ patchAngularVolume p := by
    rw [← blackCombBox_volume n, patchAngularVolume, patchCellMeasure,Measure.restrict_apply_univ]
    exact measure_mono (original_blackCombBox_subset n)
  have hP : blackPorts p = n + 3 ∧ redBit p = 0 ∧ ¬RootPortRed p :=
    ⟨hBlack,hRed,by simp [p,RootPortRed]⟩
  classical
  change _ ≤ rootPatchMeasure {d | blackPorts d.1 = n + 3 ∧ redBit d.1 = 0 ∧ ¬RootPortRed d.1}
  rw [rootPatchMeasure_shapeEvent (fun q : PatchShape =>
    blackPorts q = n + 3 ∧ redBit q = 0 ∧ ¬RootPortRed q)]
  let W (q : PatchShape) : ℝ≥0∞ :=
    @ite ℝ≥0∞ (blackPorts q = n + 3 ∧ redBit q = 0 ∧ ¬RootPortRed q)
      (Classical.propDecidable _) (patchWeight q * patchAngularVolume q) 0
  have hmass := ENNReal.le_tsum (f := W) p
  have hW : W p = patchWeight p * patchAngularVolume p := ite_eq_left hP
  rw [hW] at hmass
  refine le_trans ?_ hmass
  rw [hPatch, mul_pow, pow_succ]
  calc
    _ = Q ^ n * Q * (B * A ^ n) := by ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl hVol

end WP.V5.Brownian.BC.OrdinaryOffspring
