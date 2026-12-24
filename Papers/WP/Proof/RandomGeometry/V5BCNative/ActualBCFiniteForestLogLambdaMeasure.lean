import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCAngleLogRatioMeasure
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.GlobalCubic
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.CellDictionary

/-! Every original finite Brownian shape has one exact product coordinate
change from its strict angle region to all its original log-lambda ratios. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common CyclicReroot VertexRoot WP.V5.Brownian.BC.Geometry

/-- The pair of log-lambda ratios at each original internal node. -/
def bcFiniteForestLogLambdaRatios (s : Shape) (x : Coordinates s) : Coordinates s :=
  fun j => bcAngleLogLambdaRatios (x j)

/-- The coordinate formula at a developed cubic vertex is exactly the
difference of its original lambda logarithms. -/
theorem actual_bc_vertex_log_lambda_ratios (c : Code) (v : Vertex c) (p : ℝ × ℝ)
    (hv : vertexAngles c v = some p) (hp : p ∈ actualBCTwoLeafOpenCell) :
    bcAngleLogLambdaRatios p =
      (Real.log (vertexLambdas c v 1) - Real.log (vertexLambdas c v 0),
        Real.log (vertexLambdas c v 2) - Real.log (vertexLambdas c v 0)) := by
  simp only [vertexLambdas,hv,Fin.isValue,show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,ite_eq_left]
  exact bc_angle_log_lambda_ratios_readout p.1 p.2 (incomingLambda c v) (Real.exp_pos _)
    hp.1 hp.2.1 hp.2.2

/-- Strict admissibility places each stored coordinate in the genuine
open cubic angle region, including cuts with positive incoming type. -/
theorem actual_bc_strict_node_angles (s : Shape) (θ : ℝ) (x : Coordinates s)
    (hx : StrictAdmissible θ s x) (j : Fin s.numNodes) :
    x j ∈ actualBCTwoLeafOpenCell := by
  induction s generalizing θ with
  | nil => exact Fin.elim0 j
  | node u l r hl hr =>
    cases u
    have hJ : j.val < l.numNodes + r.numNodes + 1 := by
      simpa [BinaryTree.numNodes,add_assoc,add_comm,add_left_comm] using j.isLt
    by_cases h0 : j.val = 0
    · have hRoot : j = ⟨0,by simp only [BinaryTree.numNodes]; omega⟩ := Fin.ext h0
      rw [hRoot]
      change firstAngles l r x ∈ actualBCTwoLeafOpenCell
      exact ⟨hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.2.1⟩
    · by_cases hL : j.val ≤ l.numNodes
      · let k : Fin l.numNodes := ⟨j.val - 1,by omega⟩
        have he : leftCoordinates l r x k = x j := by
          apply congrArg x
          apply Fin.ext
          change j.val - 1 + 1 = j.val
          omega
        rw [←he]
        exact hl _ _ hx.2.2.2.2.2.2.1 k
      · let k : Fin r.numNodes := ⟨j.val - l.numNodes - 1,by omega⟩
        have he : rightCoordinates l r x k = x j := by
          apply congrArg x
          apply Fin.ext
          change l.numNodes + (j.val - l.numNodes - 1) + 1 = j.val
          omega
        rw [←he]
        exact hr _ _ hx.2.2.2.2.2.2.2 k

private theorem measurable_bc_angle_log_ratios : Measurable bcAngleLogLambdaRatios := by
  unfold bcAngleLogLambdaRatios
  have h := Real.measurable_log.comp Real.continuous_sin.measurable
  exact ((h.comp measurable_fst).sub (h.comp (measurable_fst.add measurable_snd))).prodMk
    ((h.comp measurable_snd).sub (h.comp (measurable_fst.add measurable_snd)))

theorem measurable_bc_finite_forest_log_lambda_ratios (s : Shape) :
    Measurable (bcFiniteForestLogLambdaRatios s) :=
  measurable_pi_iff.mpr (fun j => measurable_bc_angle_log_ratios.comp (measurable_pi_apply j))

/-- Product log-lambda coordinates preserve the original Lebesgue
angle volume on the exact admissible region of every finite shape. -/
theorem actual_bc_finite_forest_log_lambda_pushforward (s : Shape) (θ : ℝ) :
    (cellMeasure θ s).map (bcFiniteForestLogLambdaRatios s) =
      (angleVolume s).restrict
        (bcFiniteForestLogLambdaRatios s '' {x | StrictAdmissible θ s x}) := by
  let A := actualBCTwoLeafOpenCell
  let B := bcAngleLogLambdaRatios '' A
  let U : Set (Coordinates s) := Set.univ.pi (fun _ => A)
  let V : Set (Coordinates s) := Set.univ.pi (fun _ => B)
  let S : Set (Coordinates s) := {x | StrictAdmissible θ s x}
  let f := bcFiniteForestLogLambdaRatios s
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
  have hU : MeasurableSet U := MeasurableSet.univ_pi (fun _ => hA)
  have hS : MeasurableSet S := measurableSet_strictAdmissible s θ
  have hSub : S ⊆ U := fun x hx j _ => actual_bc_strict_node_angles s θ x hx j
  have hf : Measurable f := measurable_bc_finite_forest_log_lambda_ratios s
  have hInject : InjOn f U := by
    intro x hx y hy he
    funext j
    exact actual_bc_angle_log_ratios_injOn (hx j (mem_univ _)) (hy j (mem_univ _)) (congrFun he j)
  have hImg : MeasurableSet (f '' S) := hS.image_of_measurable_injOn hf (hInject.mono hSub)
  have hImgV : f '' S ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩ j _
    exact ⟨x j,hSub hx j (mem_univ _),rfl⟩
  have hPre : f ⁻¹' (f '' S) ∩ U = S := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,he⟩,hx⟩
      exact hInject (hSub hy) hx he ▸ hy
    · intro hx
      exact ⟨⟨x,hx,rfl⟩,hSub hx⟩
  have hProduct : ((angleVolume s).restrict U).map f = (angleVolume s).restrict V := by
    change ((Measure.pi (fun _ : Fin s.numNodes => (volume : Measure (ℝ × ℝ)))).restrict U).map
      f = (Measure.pi (fun _ : Fin s.numNodes => (volume : Measure (ℝ × ℝ)))).restrict V
    rw [show U = Set.univ.pi (fun _ => A) from rfl,Measure.restrict_pi_pi,
      show V = Set.univ.pi (fun _ => B) from rfl,Measure.restrict_pi_pi]
    exact (measurePreserving_pi (fun _ : Fin s.numNodes => volume.restrict A)
      (fun _ : Fin s.numNodes => volume.restrict B) (fun _ =>
        ⟨measurable_bc_angle_log_ratios,actual_bc_angle_log_ratios_pushforward⟩)).map_eq
  have hRestricted := Measure.restrict_map (μ := (angleVolume s).restrict U) hf hImg
  rw [hProduct,Measure.restrict_restrict hImg,inter_eq_left.mpr hImgV,
    Measure.restrict_restrict (hf hImg),hPre] at hRestricted
  rw [Common.Followup.cellMeasure_eq_strict]
  exact hRestricted.symm

private theorem bc_cubic_angle_is_coordinate (s : Shape) (x : Coordinates s) (i : CubicIndex s) :
    ∃ j : Fin s.numNodes, cubicAngles s x i = x j := by
  induction s with
  | nil => exact Empty.elim i
  | node u l r hl hr =>
    cases u
    rcases i with _ | (i | i)
    · exact ⟨⟨0,by simp only [BinaryTree.numNodes]; omega⟩,rfl⟩
    · obtain ⟨j,hj⟩ := hl (leftCoordinates l r x) i
      exact ⟨⟨j.val+1,by have := j.isLt; simp only [BinaryTree.numNodes]; omega⟩,hj⟩
    · obtain ⟨j,hj⟩ := hr (rightCoordinates l r x) i
      exact ⟨⟨l.numNodes+j.val+1,by have := j.isLt; simp only [BinaryTree.numNodes]; omega⟩,hj⟩

/-- Every actual developed cubic triangle reads one of the original
product log-lambda coordinate pairs in the same finite geometry. -/
theorem actual_bc_finite_forest_cubic_log_lambda_readout (θ : ℝ) (t : FiniteTree)
    (ht : StrictAdmissible θ t.1 t.2) (i : CubicIndex t.1) :
    let v := actualCubicVertex t i
    ∃ j : Fin t.1.numNodes, bcFiniteForestLogLambdaRatios t.1 t.2 j =
      (Real.log (vertexLambdas (.inl t) v 1) - Real.log (vertexLambdas (.inl t) v 0),
        Real.log (vertexLambdas (.inl t) v 2) - Real.log (vertexLambdas (.inl t) v 0)) := by
  intro v
  obtain ⟨j,hj⟩ := bc_cubic_angle_is_coordinate t.1 t.2 i
  have hv := actual_vertexAngles_cubic t i
  change vertexAngles (.inl t) v = some (cubicAngles t.1 t.2 i) at hv
  rw [hj] at hv
  exact ⟨j,actual_bc_vertex_log_lambda_ratios _ v (t.2 j) hv
    (actual_bc_strict_node_angles t.1 θ t.2 ht j)⟩

/-- Keep the original shape and read its complete log-lambda coordinates. -/
def bcFiniteTreeLogLambdaRatios (t : FiniteTree) : FiniteTree :=
  ⟨t.1,bcFiniteForestLogLambdaRatios t.1 t.2⟩

theorem measurable_bc_finite_tree_log_lambda_ratios : Measurable bcFiniteTreeLogLambdaRatios := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  exact (WP.V5.BC.measurable_sigma_inclusion s).comp
    (measurable_bc_finite_forest_log_lambda_ratios s)

/-- The original finite size measure is the exact sum of the restricted
Lebesgue measures in the literal log-lambda coordinates. -/
theorem actual_bc_finite_cell_sum_log_lambda_pushforward (N : ℕ) :
    (finiteCellSum N).map bcFiniteTreeLogLambdaRatios =
      Measure.sum (fun s : Shape => if s.numLeaves = N then
        ((angleVolume s).restrict (bcFiniteForestLogLambdaRatios s ''
          {x | StrictAdmissible 0 s x})).map (Sigma.mk s) else 0) := by
  unfold finiteCellSum
  rw [Measure.map_sum measurable_bc_finite_tree_log_lambda_ratios.aemeasurable]
  congr 1
  funext s
  split_ifs with hs
  · have h₁ : Measurable (Sigma.mk s : Coordinates s → FiniteTree) :=
      WP.V5.BC.measurable_sigma_inclusion s
    have h₂ := measurable_bc_finite_forest_log_lambda_ratios s
    rw [Measure.map_map measurable_bc_finite_tree_log_lambda_ratios h₁]
    change (cellMeasure 0 s).map (Sigma.mk s ∘ bcFiniteForestLogLambdaRatios s) = _
    rw [←Measure.map_map h₁ h₂,actual_bc_finite_forest_log_lambda_pushforward]
  · exact Measure.map_zero _

/-- The labelled product log-lambda law preserves the exact original
shape and nonroot cusp permutation measure at every finite size. -/
theorem actual_bc_labelled_finite_log_lambda_pushforward (N : ℕ) :
    (labelledChartConstant N • labelledCellSum N).map (Prod.map bcFiniteTreeLogLambdaRatios id) =
      labelledChartConstant N •
        (Measure.sum (fun s : Shape => if s.numLeaves = N then
          ((angleVolume s).restrict (bcFiniteForestLogLambdaRatios s ''
            {x | StrictAdmissible 0 s x})).map (Sigma.mk s) else 0)).prod
          (Measure.count : Measure (Equiv.Perm (Fin N))) := by
  let ν := (Measure.count : Measure (Equiv.Perm (Fin N)))
  let _ : IsFiniteMeasure (finiteCellSum N) := ⟨by
    rw [finiteCellSum_mass]
    exact lt_top_iff_ne_top.mpr (CoefficientRoot.actual_treeCoefficient_finite N 0)⟩
  have hm := measurable_bc_finite_tree_log_lambda_ratios
  have hProd :
      ((finiteCellSum N).prod ν).map (Prod.map bcFiniteTreeLogLambdaRatios id) =
        ((finiteCellSum N).map bcFiniteTreeLogLambdaRatios).prod ν := by
    rw [←Measure.map_prod_map (finiteCellSum N) ν hm measurable_id,Measure.map_id]
  rw [Measure.map_smul _ (hm.prodMap measurable_id).aemeasurable,labelledCellSum,hProd,
    actual_bc_finite_cell_sum_log_lambda_pushforward]

end WP.V5.Brownian.BC.FiniteForestGeometry
