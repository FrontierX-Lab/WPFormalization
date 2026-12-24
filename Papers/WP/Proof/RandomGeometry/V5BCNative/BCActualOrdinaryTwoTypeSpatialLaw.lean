import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOffspringAperiodicity
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryAngularBranching
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryAngularDegreeLabelMoments
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.OffspringExponentialMoment

/-! Exact two-type spatial law of the alternating embedding. The type-zero
offspring and ordered displacement law are the actual original ones; a
type-one vertex has one child and zero displacement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot RedSlots CutRootComparison

private def originalOrdinaryRootJointLaw : Measure OrdinaryRootForest :=
  (criticalTreeMeasure (Real.pi / 2)).map ordinaryRootReadout

private def originalOrdinaryRootDegreeLaw (k : ℕ) : Measure OrdinaryRootForest :=
  (originalOrdinaryRootJointLaw (ordinaryRootOffspringCountSet k))⁻¹ •
    originalOrdinaryRootJointLaw.restrict (ordinaryRootOffspringCountSet k)

/-- The native offspring law of a type-zero or inserted type-one vertex. -/
def actualAlternatingOffspringLaw : Bool → Measure ℕ
  | false => originalOrdinaryRootJointLaw.map (fun r => (ordinaryRootBlackOrder r.1).length)
  | true => Measure.dirac 1

/-- Actual ordered displacement law at a type and offspring count. -/
def actualAlternatingDisplacementLaw : Bool → (k : ℕ) → Measure (Fin k → ℝ)
  | false,k => (originalOrdinaryRootDegreeLaw k).map (ordinaryRootDisplacementVector k)
  | true,_ => Measure.dirac (fun _ => 0)

private theorem originalOrdinaryRootDegreeLaw_map_rootPatch (k : ℕ) :
    (originalOrdinaryRootJointLaw.restrict (ordinaryRootOffspringCountSet k)).map
      ordinaryRootPatchReadout = rootPatchMeasure.restrict (ordinaryAngularDegreeSet (k + 1)) := by
  let S := ordinaryAngularDegreeSet (k + 1)
  have hS : MeasurableSet S :=
    measurableSet_shapeEvent fun p => blackPorts p = k + 1 ∧ ¬RootPortRed p
  have hp (r : OrdinaryRootForest) : ¬RootPortRed (ordinaryRootTagPatch r.1) := by
    change r.1.2.map Sum.inr ≠ some (Sum.inl ())
    cases r.1.2 <;> simp
  have hDegree : ordinaryRootOffspringCountSet k = ordinaryRootPatchReadout ⁻¹' S := by
    ext r
    change (ordinaryRootBlackOrder r.1).length = k ↔
      blackPorts (ordinaryRootTagPatch r.1) = k + 1 ∧ ¬RootPortRed (ordinaryRootTagPatch r.1)
    rw [ordinaryRootBlackOrder_length, and_iff_left (hp r)]
    let p := ordinaryRootTagPatch r.1
    have hK := blackPorts_redBit p
    have hR : redBit p ≤ 1 := by unfold redBit; split <;> omega
    have hL : 0 < p.shape.numLeaves := by
      rw [BinaryTree.numLeaves_eq_numNodes_succ]
      omega
    rw [VertexRoot.totalDegree,leafIndex_card] at hK
    change blackPorts p - 1 = k ↔ blackPorts p = k + 1
    omega
  have hRoot : originalOrdinaryRootJointLaw.map ordinaryRootPatchReadout = cutRootMeasure := by
    unfold originalOrdinaryRootJointLaw
    rw [Measure.map_map measurable_ordinaryRootPatchReadout measurable_ordinaryRootReadout]
    exact ordinaryCriticalHalf_map_rootPatch
  rw [hDegree, ← Measure.restrict_map measurable_ordinaryRootPatchReadout hS, hRoot]
  unfold cutRootMeasure
  rw [Measure.restrict_restrict hS, inter_eq_left.mpr (fun _ hr => hr.2)]

private theorem originalOrdinaryRootDegreeLaw_mass (k : ℕ) :
    originalOrdinaryRootJointLaw (ordinaryRootOffspringCountSet k) =
      rootPatchMeasure (ordinaryAngularDegreeSet (k + 1)) := by
  have h := congrArg (fun μ : Measure RootBlobSeed => μ univ)
    (originalOrdinaryRootDegreeLaw_map_rootPatch k)
  simpa only [Measure.map_apply measurable_ordinaryRootPatchReadout MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ] using h

/-- Every type-zero coordinate is exactly the original fixed-degree
conditional angular displacement of the corresponding true black child. -/
theorem actualAlternatingDisplacementLaw_typeZero_marginal (k : ℕ) (j : Fin k) :
    (actualAlternatingDisplacementLaw false k).map (fun v => v j) =
      ordinaryAngularConditionalLabel (k + 1) (j.val + 1) := by
  have hReadout : Measurable (ordinaryRootDisplacementVector k) :=
    Measurable.of_eval fun i =>
      (measurable_ordinaryAngularOutgoingLabel (i.val + 1)).comp measurable_ordinaryRootPatchReadout
  change (((originalOrdinaryRootJointLaw (ordinaryRootOffspringCountSet k))⁻¹ •
      originalOrdinaryRootJointLaw.restrict (ordinaryRootOffspringCountSet k)).map
        (ordinaryRootDisplacementVector k)).map (fun v => v j) = _
  rw [Measure.map_map (measurable_pi_apply j) hReadout,
    Measure.map_smul _ ((measurable_pi_apply j).comp hReadout).aemeasurable,
    originalOrdinaryRootDegreeLaw_mass]
  have hComp : (fun v : Fin k → ℝ => v j) ∘ ordinaryRootDisplacementVector k =
      ordinaryAngularOutgoingLabel (j.val + 1) ∘ ordinaryRootPatchReadout := rfl
  rw [hComp, ← Measure.map_map (measurable_ordinaryAngularOutgoingLabel _)
    measurable_ordinaryRootPatchReadout, originalOrdinaryRootDegreeLaw_map_rootPatch]
  rfl

/-- The inserted type-one step carries literal zero in every coordinate. -/
theorem actualAlternatingDisplacementLaw_typeOne_marginal (k : ℕ) (j : Fin k) :
    (actualAlternatingDisplacementLaw true k).map (fun v => v j) = Measure.dirac (0 : ℝ) := by
  change (Measure.dirac (fun _ : Fin k => (0 : ℝ))).map (fun v => v j) = _
  rw [Measure.map_dirac' (measurable_pi_apply j)]

private theorem measurable_orderedChildVector (k : ℕ) :
    Measurable (ordinaryOrderedFiniteChildren k) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  apply Measurable.of_eval
  intro j
  let R := Coordinates p.1 × (OrdinaryRootBlackSlot p.1 p.2 → FiniteTree)
  by_cases h : (ordinaryRootBlackOrder p).length = k
  · let i := ordinaryRootBlackOrderEquiv p (Fin.cast h.symm j)
    let F (r : R) : FiniteTree := r.2 i
    have hm : Measurable F := (measurable_pi_apply i).comp measurable_snd
    have he : (fun x : R => ordinaryOrderedFiniteChildren k ⟨p,x⟩ j) = F :=
      funext fun _ => dite_eq_left h
    exact he.symm ▸ hm
  · have he : (fun x : R => ordinaryOrderedFiniteChildren k ⟨p,x⟩ j) = fun _ =>
        (⟨.nil,WP.V5.BC.emptyCoordinates⟩ : FiniteTree) := funext fun _ => dite_eq_right h
    exact he.symm ▸ measurable_const

/-- The full ordered original displacement vector and complete child
subtrees factor under the normalized degree law. -/
theorem actualAlternatingDisplacementLaw_typeZero_children (k : ℕ) :
    (originalOrdinaryRootDegreeLaw k).map
        (fun r => (ordinaryRootDisplacementVector k r, ordinaryOrderedFiniteChildren k r)) =
      (actualAlternatingDisplacementLaw false k).prod
        (Measure.pi fun _ : Fin k => criticalTreeMeasure (Real.pi / 2)) := by
  have h := ordinaryCriticalHalf_displacements_children_independent k
  have hf : Measurable (ordinaryRootDisplacementVector k) :=
    Measurable.of_eval fun i =>
      (measurable_ordinaryAngularOutgoingLabel (i.val + 1)).comp measurable_ordinaryRootPatchReadout
  have hBoth := hf.prodMk (measurable_orderedChildVector k)
  let _ : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  let _ : IsProbabilityMeasure (Measure.pi (fun _ : Fin k => criticalTreeMeasure (Real.pi / 2))) :=
    inferInstance
  dsimp only [originalOrdinaryRootDegreeLaw,actualAlternatingDisplacementLaw]
  rw [Measure.map_smul _ hBoth.aemeasurable,Measure.map_smul _ hf.aemeasurable,
    Measure.prod_smul_left]
  exact congrArg _ h

/-- All outgoing marginals of the actual alternating two-type law have
the polynomial fifth moment needed by the spatial invariance principle. -/
theorem actualAlternatingDisplacementLaw_marginal_fifthMoment :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (b : Bool) (k : ℕ) (j : Fin k),
      (∫⁻ x, ENNReal.ofReal (|x| ^ 5) ∂(actualAlternatingDisplacementLaw b k).map (fun v => v j)) ≤
        C * (((k + 1 : ℕ) : ℝ≥0∞) ^ 10) := by
  obtain ⟨C,hC,h⟩ := ordinaryAngularConditionalLabel_fifthMoment_polynomial
  refine ⟨C,hC,?_⟩
  intro b k j
  cases b
  · rw [actualAlternatingDisplacementLaw_typeZero_marginal]
    exact h (k + 1) (j.val + 1) (by omega) (by omega)
  · rw [actualAlternatingDisplacementLaw_typeOne_marginal]
    simp

/-- The type-zero law is the same native increment law after subtracting one. -/
theorem actualAlternatingOffspringLaw_typeZero_increment :
    (actualAlternatingOffspringLaw false).map (fun k : ℕ => (k : ℤ) - 1) =
      actualBCOffspringIncrement := by
  let g (r : OrdinaryRootForest) := (ordinaryRootBlackOrder r.1).length
  have hg : Measurable g := by
    apply WP.V5.BC.measurable_sigma_sections
    intro p
    change Measurable (fun _ => (ordinaryRootBlackOrder p).length)
    exact measurable_const
  change (originalOrdinaryRootJointLaw.map g).map (fun k : ℕ => (k : ℤ) - 1) = _
  unfold originalOrdinaryRootJointLaw
  rw [Measure.map_map (measurable_of_countable _) hg,
    Measure.map_map ((measurable_of_countable (fun k : ℕ => (k : ℤ) - 1)).comp hg)
      measurable_ordinaryRootReadout]
  have hEq : ((fun k : ℕ => (k : ℤ) - 1) ∘ g) ∘ ordinaryRootReadout =
      fun t => (blackPorts (ordinaryRootPatchReadout (ordinaryRootReadout t)).1 : ℤ) - 2 := by
    funext t
    let r := ordinaryRootReadout t
    let p := ordinaryRootTagPatch r.1
    change (((ordinaryRootBlackOrder r.1).length : ℕ) : ℤ) - 1 = (blackPorts p : ℤ) - 2
    have h := ordinaryRootBlackOrder_length r.1
    have hTot := blackPorts_redBit p
    have hR : redBit p ≤ 1 := by unfold redBit; split <;> omega
    have hN : 0 < p.shape.numLeaves := by rw [BinaryTree.numLeaves_eq_numNodes_succ]; omega
    rw [VertexRoot.totalDegree,leafIndex_card] at hTot
    change (ordinaryRootBlackOrder r.1).length = blackPorts p - 1 at h
    rw [h]
    omega
  rw [hEq]
  exact ordinaryCriticalHalf_map_rootIncrement

/-- Exact native atoms of the type-zero offspring law. -/
theorem actualAlternatingOffspringLaw_typeZero_atom (k : ℕ) :
    actualAlternatingOffspringLaw false {k} = rawOffspringWeight k := by
  have h := congrArg (fun μ : Measure ℤ => μ {((k : ℤ) - 1)})
    actualAlternatingOffspringLaw_typeZero_increment
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    actualBCOffspringIncrement_atom] at h
  have hSet : (fun j : ℕ => (j : ℤ) - 1) ⁻¹' {((k : ℤ) - 1)} = {k} := by
    ext j
    simp
  rwa [hSet] at h

/-- The type-zero offspring law has positive mass at zero. -/
theorem actualAlternatingOffspringLaw_typeZero_zero_pos :
    0 < actualAlternatingOffspringLaw false {0} := by
  rw [actualAlternatingOffspringLaw_typeZero_atom]
  exact original_zero_offspring_weight_pos

/-- Both types have mean one in the alternating embedding. -/
theorem actualAlternatingOffspringLaw_mean_one (b : Bool) :
    (∑' k : ℕ, (k : ℝ≥0∞) * actualAlternatingOffspringLaw b {k}) = 1 := by
  cases b with
  | false =>
    simp_rw [actualAlternatingOffspringLaw_typeZero_atom]
    exact original_ordinary_offspring_mean_one
  | true =>
    change (∑' k : ℕ, (k : ℝ≥0∞) * Measure.dirac (1 : ℕ) {k}) = 1
    rw [tsum_eq_single 1]
    · simp
    intro k hk
    simp [Ne.symm hk]

/-- The exact native exponential offspring moment works for each type. -/
theorem actualAlternatingOffspringLaw_exponential_moment :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : Bool,
      (∑' k : ℕ, ENNReal.ofReal (Real.exp (δ * (k : ℝ))) *
        actualAlternatingOffspringLaw b {k}) ≠ ∞ := by
  obtain ⟨δ,hδ,h⟩ := original_offspring_exponential_moment
  refine ⟨δ,hδ,?_⟩
  intro b
  cases b with
  | false =>
    simp_rw [actualAlternatingOffspringLaw_typeZero_atom]
    exact h
  | true =>
    change (∑' k : ℕ, ENNReal.ofReal (Real.exp (δ * (k : ℝ))) * Measure.dirac (1 : ℕ) {k}) ≠ ∞
    rw [tsum_eq_single 1]
    · simp
    intro k hk
    simp [Ne.symm hk]

/-- Each actual coordinate of either type is symmetric about zero. -/
theorem actualAlternatingDisplacementLaw_marginal_symmetric (b : Bool) (k : ℕ) (j : Fin k) :
    let μ := (actualAlternatingDisplacementLaw b k).map (fun v => v j)
    μ.map (fun x : ℝ => -x) = μ := by
  dsimp only
  cases b with
  | false =>
    rw [actualAlternatingDisplacementLaw_typeZero_marginal]
    unfold ordinaryAngularConditionalLabel
    rw [Measure.map_smul _ measurable_neg.aemeasurable]
    rw [ordinaryAngularOutgoingLabel_degree_symmetric (k + 1) (j.val + 1) (by omega) (by omega)]
  | true =>
    rw [actualAlternatingDisplacementLaw_typeOne_marginal, Measure.map_dirac' measurable_neg]
    simp

/-- The two-type displacement coordinates have genuine zero mean. -/
theorem actualAlternatingDisplacementLaw_marginal_mean_zero (b : Bool) (k : ℕ) (j : Fin k) :
    (∫ x : ℝ, x ∂(actualAlternatingDisplacementLaw b k).map (fun v => v j)) = 0 := by
  let μ := (actualAlternatingDisplacementLaw b k).map (fun v => v j)
  have h := integral_map (μ := μ) (measurable_neg : Measurable (fun x : ℝ => -x)).aemeasurable
    (f := (id : ℝ → ℝ)) measurable_id.aestronglyMeasurable
  have hSym : μ.map (fun x : ℝ => -x) = μ :=
    actualAlternatingDisplacementLaw_marginal_symmetric b k j
  rw [hSym] at h
  change (∫ x : ℝ, x ∂μ) = ∫ x : ℝ, -x ∂μ at h
  rw [integral_neg] at h
  change (∫ x : ℝ, x ∂μ) = 0
  linarith

end WP.V5.Brownian.BC.OrdinaryOffspring
