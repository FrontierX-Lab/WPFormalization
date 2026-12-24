import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCAngleLambdaJacobian
import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.FiniteWPLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.StrictBoundary
import Papers.WP.Proof.RandomGeometry.V5BCNative.CellMeasurable.MeasurableCells

/-! The exact two-leaf slice of the original BC trees is one open
two-angle cell with the original two choices of leaf labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common CyclicReroot WP.V5.Brownian.BC.Geometry

def actualBCTwoLeafShape : Shape := .node () .nil .nil

theorem actual_bc_two_leaf_shape_iff (s : Shape) :
    s.numLeaves = 2 ↔ s = actualBCTwoLeafShape := by
  constructor
  · cases s with
    | nil => intro h; contradiction
    | node u L R =>
      cases u
      intro h
      have hSize : L.numLeaves + R.numLeaves = 2 := h
      have hL := BinaryTree.numLeaves_pos L
      have hR := BinaryTree.numLeaves_pos R
      have one_leaf (T : Shape) (hT : T.numLeaves = 1) : T = .nil := by
        cases T with
        | nil => rfl
        | node u l r =>
          change l.numLeaves + r.numLeaves = 1 at hT
          have hl := BinaryTree.numLeaves_pos l
          have hr := BinaryTree.numLeaves_pos r
          omega
      rw [one_leaf L (by omega),one_leaf R (by omega)]
      rfl
  · rintro rfl
    rfl

/-- The actual incoming type zero, two-angle strict cell. -/
def actualBCTwoLeafOpenCell : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < Real.pi}

def actualBCTwoLeafTree (p : ℝ × ℝ) : FiniteTree :=
  ⟨actualBCTwoLeafShape,fun _ => p⟩

theorem actual_bc_two_leaf_strict_iff (p : ℝ × ℝ) :
    StrictAdmissible 0 (actualBCTwoLeafTree p).1 (actualBCTwoLeafTree p).2 ↔
      p ∈ actualBCTwoLeafOpenCell := by
  change (0 ≤ (0 : ℝ) ∧ 0 < Real.pi ∧
    0 < p.1 ∧ 0 < p.2 ∧ 0 < p.1 + p.2 ∧ p.1 + p.2 < Real.pi ∧
    (0 ≤ p.1 ∧ p.1 < Real.pi) ∧ (0 ≤ p.2 ∧ p.2 < Real.pi)) ↔ _
  constructor
  · rintro ⟨_,_,h₁,h₂,_,h₃,_,_⟩
    exact ⟨h₁,h₂,h₃⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨le_rfl,Real.pi_pos,h₁,h₂,add_pos h₁ h₂,h₃,
      ⟨h₁.le,by linarith⟩,⟨h₂.le,by linarith⟩⟩

theorem actual_bc_two_leaf_mem_cell_iff (p : ℝ × ℝ) :
    Admissible 0 (actualBCTwoLeafTree p).1 (actualBCTwoLeafTree p).2 ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1 + p.2 ∧ p.1 + p.2 < Real.pi := by
  change (0 ≤ (0 : ℝ) ∧ 0 < Real.pi ∧ 0 < p.1 + p.2 ∧ p.1 + p.2 < Real.pi ∧
    (0 ≤ p.1 ∧ p.1 < Real.pi) ∧ (0 ≤ p.2 ∧ p.2 < Real.pi)) ↔ _
  constructor
  · rintro ⟨_,_,h₀,h₃,⟨h₁,_⟩,⟨h₂,_⟩⟩
    exact ⟨h₁,h₂,h₀,h₃⟩
  · rintro ⟨h₁,h₂,h₀,h₃⟩
    exact ⟨le_rfl,Real.pi_pos,h₀,h₃,⟨h₁,by linarith⟩,⟨h₂,by linarith⟩⟩

theorem actual_bc_two_leaf_tree_surjective (t : FiniteTree) (h : t.1.numLeaves = 2) :
    ∃ p, actualBCTwoLeafTree p = t := by
  obtain ⟨s,x⟩ := t
  obtain rfl := (actual_bc_two_leaf_shape_iff s).mp h
  let j : Fin actualBCTwoLeafShape.numNodes := ⟨0,by decide⟩
  refine ⟨x j,?_⟩
  change (Sigma.mk actualBCTwoLeafShape (fun _ => x j) : FiniteTree) =
    Sigma.mk actualBCTwoLeafShape x
  apply congrArg (fun y => (Sigma.mk actualBCTwoLeafShape y : FiniteTree))
  funext i
  apply congrArg x
  apply Fin.ext
  have hi := i.isLt
  change i.val < 1 at hi
  change 0 = i.val
  omega

theorem actual_bc_two_leaf_root_lambda (p : ℝ × ℝ) :
    let t := actualBCTwoLeafTree p
    let v := addressVertex (.inl t) [] (by rfl)
    vertexLambdas (.inl t) v 0 = 1 ∧
      vertexLambdas (.inl t) v 1 = Real.sin p.1 / Real.sin (p.1 + p.2) ∧
      vertexLambdas (.inl t) v 2 = Real.sin p.2 / Real.sin (p.1 + p.2) := by
  simp [vertexLambdas,incomingLambda,incomingLabel,vertexAngles,addressVertex,trace,initialState,
    nodeAngles,actualBCTwoLeafTree,actualBCTwoLeafShape,decode,firstAngles]

/-- The two log-ratios on the literal cubic triangle of the original
two-leaf tree are the actual angle map. -/
theorem actual_bc_two_leaf_cubic_log_ratios (p : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell) :
    let t := actualBCTwoLeafTree p
    let v := addressVertex (.inl t) [] (by rfl)
    bcAngleLogLambdaRatios p =
      (Real.log (vertexLambdas (.inl t) v 1) - Real.log (vertexLambdas (.inl t) v 0),
        Real.log (vertexLambdas (.inl t) v 2) - Real.log (vertexLambdas (.inl t) v 0)) := by
  obtain ⟨h₁,h₂,h₃⟩ := actual_bc_two_leaf_root_lambda p
  intro t v
  rw [h₁,h₂,h₃]
  simpa only [one_mul] using
    bc_angle_log_lambda_ratios_readout p.1 p.2 1 zero_lt_one hp.1 hp.2.1 hp.2.2

private theorem bc_angle_measure_two_leaf :
    (volume : Measure (ℝ × ℝ)).map (fun p (_ : Fin 1) => p) =
      angleVolume actualBCTwoLeafShape := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ × ℝ)
  exact ((MeasureTheory.measurePreserving_piUnique
    (fun _ : Fin 1 => (volume : Measure (ℝ × ℝ)))).symm e).map_eq

theorem measurable_actual_bc_two_leaf_tree : Measurable actualBCTwoLeafTree :=
  (WP.V5.BC.measurable_sigma_inclusion actualBCTwoLeafShape).comp
    (measurable_pi_iff.mpr fun _ => measurable_id)

/-- The whole unnormalized size-two measure is the exact planar
Lebesgue measure on the original strict cell. -/
theorem actual_bc_finite_cell_two_leaf :
    finiteCellSum 2 = ((volume : Measure (ℝ × ℝ)).restrict actualBCTwoLeafOpenCell).map
      actualBCTwoLeafTree := by
  classical
  let embed (p : ℝ × ℝ) : Coordinates actualBCTwoLeafShape := fun _ => p
  have hEmbed : MeasurePreserving embed volume (angleVolume actualBCTwoLeafShape) :=
    ⟨measurable_pi_iff.mpr fun _ => measurable_id,bc_angle_measure_two_leaf⟩
  have hPre : embed ⁻¹' {x | StrictAdmissible 0 actualBCTwoLeafShape x} = actualBCTwoLeafOpenCell :=
    Set.ext fun p => actual_bc_two_leaf_strict_iff p
  have hMP := hEmbed.restrict_preimage (measurableSet_strictAdmissible actualBCTwoLeafShape 0)
  rw [hPre,← Common.Followup.cellMeasure_eq_strict] at hMP
  have ht : finiteCellSum 2 =
      (cellMeasure 0 actualBCTwoLeafShape).map (Sigma.mk actualBCTwoLeafShape) := by
    ext s hs
    rw [finiteCellSum,Measure.sum_apply _ hs,tsum_eq_single (b := actualBCTwoLeafShape)]
    · simp [actualBCTwoLeafShape,BinaryTree.numLeaves]
    · intro t ht
      simp [(actual_bc_two_leaf_shape_iff t).not.mpr ht]
  rw [ht,← hMP.map_eq,Measure.map_map
    (WP.V5.BC.measurable_sigma_inclusion actualBCTwoLeafShape) hMP.measurable]
  rfl

/-- The two-leaf chart has the original coefficient two and retains
each of the actual nonroot cusp permutations. -/
theorem actual_bc_labelled_cell_two_leaf :
    labelledChartConstant 2 • labelledCellSum 2 =
      (2 : ℝ≥0∞) • (((volume : Measure (ℝ × ℝ)).restrict actualBCTwoLeafOpenCell).prod
        (Measure.count : Measure (Equiv.Perm (Fin 2)))).map (Prod.map actualBCTwoLeafTree id) := by
  let μ := (volume : Measure (ℝ × ℝ)).restrict actualBCTwoLeafOpenCell
  let ν : Measure (Equiv.Perm (Fin 2)) := Measure.count
  have h : (μ.map actualBCTwoLeafTree).prod ν =
      (μ.prod ν).map (Prod.map actualBCTwoLeafTree id) := by
    conv_lhs => rw [← Measure.map_id (μ := ν)]
    exact Measure.map_prod_map μ ν measurable_actual_bc_two_leaf_tree measurable_id
  rw [labelledChartConstant,show 2 - 1 = 1 by decide,pow_one,labelledCellSum,
    actual_bc_finite_cell_two_leaf]
  exact congrArg (fun m : Measure (FiniteTree × Equiv.Perm (Fin 2)) => (2 : ℝ≥0∞) • m) h

end WP.V5.Brownian.BC.FiniteForestGeometry
