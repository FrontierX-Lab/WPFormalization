import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryAngularLocalCentering
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryAngularPatchTail
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryDegreeExponentialLower
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.FullSupport

/-! The true retained-root label has an exponential numerator tail. The
native comb lower bound keeps the conditioning denominator explicit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot CutRootComparison RedSlots

private theorem ordinaryAngularDegreeSet_cubicCount_le (K : ℕ) (d : RootBlobSeed)
    (h : d ∈ ordinaryAngularDegreeSet K) : d.1.shape.numNodes ≤ K := by
  have hK : blackPorts d.1 = K := h.1
  have hTot := blackPorts_redBit d.1
  rw [hK,VertexRoot.totalDegree,leafIndex_card,BinaryTree.numLeaves_eq_numNodes_succ] at hTot
  have hRed : redBit d.1 ≤ 1 := by unfold redBit; split <;> omega
  omega

/-- The actual cut-root degree conditioning and outgoing physical label. -/
def ordinaryAngularConditionalLabel (K i : ℕ) : Measure ℝ :=
  (rootPatchMeasure (ordinaryAngularDegreeSet K))⁻¹ •
    (rootPatchMeasure.restrict (ordinaryAngularDegreeSet K)).map (ordinaryAngularOutgoingLabel i)

private theorem ordinaryAngularDegreeLabel_tail_aux :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (K i : ℕ) (u : ℝ), 0 ≤ u →
      ((rootPatchMeasure.restrict (ordinaryAngularDegreeSet K)).map
        (ordinaryAngularOutgoingLabel i))
        {x | (K : ℝ) * u < |x|} ≤
        (2 : ℝ≥0∞) ^ (K + 1) * (C * ENNReal.ofReal ((Real.pi / 2) * Real.exp (-u / 2))) := by
  obtain ⟨C,hC,h⟩ := criticalTreeMeasure_ordinaryRootPatchLeafLabel_tail
  refine ⟨C,hC,?_⟩
  intro K i u hu
  let S := ordinaryAngularDegreeSet K
  let f := ordinaryAngularOutgoingLabel i
  let U : Set ℝ := {x | (K : ℝ) * u < |x|}
  let root := ordinaryRootPatchReadout ∘ ordinaryRootReadout
  let μ := criticalTreeMeasure (Real.pi / 2)
  have hS : MeasurableSet S := measurableSet_shapeEvent fun p => blackPorts p = K ∧ ¬RootPortRed p
  have hroot : Measurable root :=
    measurable_ordinaryRootPatchReadout.comp measurable_ordinaryRootReadout
  have hU : MeasurableSet U := measurableSet_lt measurable_const measurable_id.abs
  have hU' : MeasurableSet (f ⁻¹' U) := (measurable_ordinaryAngularOutgoingLabel i) hU
  have hsub : S ⊆ cutRootSeedSet := fun _ hd => hd.2
  have hμ : (μ.map root).restrict S = rootPatchMeasure.restrict S := by
    rw [show μ.map root = cutRootMeasure from ordinaryCriticalHalf_map_rootPatch]
    unfold cutRootMeasure
    rw [Measure.restrict_restrict hS,inter_eq_left.mpr hsub]
  change ((rootPatchMeasure.restrict S).map f) U ≤ _
  rw [← hμ, Measure.map_apply (measurable_ordinaryAngularOutgoingLabel i) hU,
    Measure.restrict_apply hU', Measure.map_apply hroot (hU'.inter hS)]
  refine le_trans (measure_mono_ae ?_) (h u hu K)
  filter_upwards [SourceConstruction.criticalTreeMeasure_ae_strict (Real.pi / 2)] with t ht
  rintro ⟨hLabel,hDegree⟩
  refine ⟨ht,ordinaryAngularDegreeSet_cubicCount_le K (root t) hDegree,?_⟩
  let d := root t
  let r := ordinaryRootReadout t
  let a := angularLeafAtRank d.1.shape (ordinaryAngularPhysicalRank d.1 i)
  change (K : ℝ) * u < |angularLeafLabel d.1.shape d.2 a| at hLabel
  cases ha : a with
  | inl j =>
    change (K : ℝ) * u < |angularLeafLabel d.1.shape d.2 a| at hLabel
    rw [ha] at hLabel
    change (K : ℝ) * u < |0| at hLabel
    have hnonneg : 0 ≤ (K : ℝ) * u := mul_nonneg (by positivity) hu
    exact ((not_lt_of_ge hnonneg) (by simpa using hLabel)).elim
  | inr j =>
    rw [ha] at hLabel
    exact ⟨j,hLabel⟩

/-- Actual conditional label tail at black degree K = n + 3. This bound
is usable without a published asymptotic for individual degree atoms. -/
theorem ordinaryAngularConditionalLabel_tail :
    ∃ A B C : ℝ≥0∞, 0 < A ∧ A ≠ ∞ ∧ 0 < B ∧ B ≠ ∞ ∧ C ≠ ∞ ∧
      ∀ (n i : ℕ) (u : ℝ), 0 ≤ u →
        ordinaryAngularConditionalLabel (n + 3) i {x | ((n + 3 : ℕ) : ℝ) * u < |x|} ≤
          (A * B ^ n)⁻¹ * ((2 : ℝ≥0∞) ^ (n + 4) *
            (C * ENNReal.ofReal ((Real.pi / 2) * Real.exp (-u / 2)))) := by
  obtain ⟨C,hCF,h⟩ := ordinaryAngularDegreeLabel_tail_aux
  obtain ⟨A,B,hA,hAF,hB,hBF,hD⟩ := ordinaryBlackDegree_exponential_lower
  refine ⟨A,B,C,hA,hAF,hB,hBF,hCF,?_⟩
  intro n i u hu
  have hs : colorDegreeSet 0 (n + 3) ⊆ ordinaryAngularDegreeSet (n + 3) :=
    fun _ h => ⟨h.1,h.2.2⟩
  have hm := (hD n).trans (measure_mono hs)
  unfold ordinaryAngularConditionalLabel
  rw [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr hm) (h (n + 3) i u hu)

/-- For every fixed actual black degree, the conditional displacement has
an exponential tail, including the one-child component. -/
theorem ordinaryAngularConditionalLabel_fixedDegree_tail (K i : ℕ) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ (u : ℝ), 0 ≤ u →
      ordinaryAngularConditionalLabel K i {x | (K : ℝ) * u < |x|} ≤
        D * ENNReal.ofReal (Real.exp (-u / 2)) := by
  obtain ⟨C,hCF,h⟩ := ordinaryAngularDegreeLabel_tail_aux
  let S := ordinaryAngularDegreeSet K
  let p := rootPatchMeasure S
  by_cases hp : p = 0
  · have hzero : rootPatchMeasure.restrict S = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      rw [Measure.restrict_apply_univ]
      exact hp
    refine ⟨0,ENNReal.zero_ne_top,?_⟩
    intro u _
    change (p⁻¹ • (rootPatchMeasure.restrict S).map (ordinaryAngularOutgoingLabel i)) _ ≤ _
    simp [hzero]
  let D := p⁻¹ * (2 : ℝ≥0∞) ^ (K + 1) * C * ENNReal.ofReal (Real.pi / 2)
  have hDF : D ≠ ∞ := by
    dsimp only [D]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hp) (by simp)) hCF)
      ENNReal.ofReal_ne_top
  refine ⟨D,hDF,?_⟩
  intro u hu
  change (p⁻¹ • (rootPatchMeasure.restrict S).map (ordinaryAngularOutgoingLabel i)) _ ≤ _
  rw [Measure.smul_apply,smul_eq_mul]
  calc
    _ ≤ p⁻¹ * ((2 : ℝ≥0∞) ^ (K + 1) *
          (C * ENNReal.ofReal ((Real.pi / 2) * Real.exp (-u / 2)))) :=
      mul_le_mul' le_rfl (h K i u hu)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity)]
      dsimp only [D]
      ac_rfl

end WP.V5.Brownian.BC.OrdinaryOffspring
