import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPFNIntrinsicInverse
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCFiniteForestLogLambdaMeasure

/-! The original product angle law has the exact normalized Lebesgue
measure in the flat intrinsic log-ratio coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped BigOperators ENNReal
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common

local notation "Flat(" s ")" => ((Fin 2 × Fin (BinaryTree.numNodes s)) → ℝ)

/-- Flattening each ordered pair in the original angle-coordinate
product is measure preserving for its literal Lebesgue normalization. -/
theorem actual_finite_wp_log_pair_flat_measurePreserving (s : Shape) :
    MeasurePreserving (actualFiniteWPLogPairFlat s) (angleVolume s)
      (volume : Measure (Flat(s))) := by
  let L := actualFiniteWPLogPairFlat s
  refine ⟨L.continuous.measurable,?_⟩
  apply (Measure.pi_eq (fun Z hZ => ?_)).symm
  have hF : L ⁻¹' Set.univ.pi Z =
      Set.univ.pi (fun j : Fin s.numNodes => (Z (0,j)) ×ˢ (Z (1,j))) := by
    ext x
    simp only [mem_preimage,mem_univ_pi,mem_prod]
    constructor
    · intro h j
      exact ⟨h (0,j),h (1,j)⟩
    · intro h p
      obtain ⟨k,j⟩ := p
      fin_cases k
      · exact (h j).1
      · exact (h j).2
  change Measure.map L (angleVolume s) (Set.univ.pi Z) =
    ∏ p, (volume : Measure ℝ) (Z p)
  rw [Measure.map_apply L.continuous.measurable (MeasurableSet.univ_pi hZ),hF]
  change (Measure.pi (fun _ : Fin s.numNodes => volume))
    (Set.univ.pi (fun j : Fin s.numNodes => (Z (0,j)) ×ˢ (Z (1,j)))) = _
  rw [Measure.pi_pi,Fintype.prod_prod_type,Fin.prod_univ_two]
  simp only [Measure.volume_eq_prod,Measure.prod_prod,Finset.prod_mul_distrib]

/-- The original admissible angle law matches flat intrinsic volume on
its own exact open range, with the literal original log-lambda map. -/
theorem actual_finite_wp_flat_log_ratio_pushforward (s : Shape) :
    let L := actualFiniteWPLogPairFlat s
    let f := L ∘ bcFiniteForestLogLambdaRatios s
    (cellMeasure 0 s).map f =
      (volume : Measure (Flat(s))).restrict (f '' {x | StrictAdmissible 0 s x}) := by
  intro L f
  let U := bcFiniteForestLogLambdaRatios s '' {x | StrictAdmissible 0 s x}
  have hL := actual_finite_wp_log_pair_flat_measurePreserving s
  have hU : MeasurableSet (L '' U) :=
    L.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
      (isOpen_actual_finite_shape_log_ratios s).measurableSet
  change (cellMeasure 0 s).map (L ∘ bcFiniteForestLogLambdaRatios s) =
    volume.restrict ((L ∘ bcFiniteForestLogLambdaRatios s) '' {x | StrictAdmissible 0 s x})
  rw [←Measure.map_map hL.measurable (measurable_bc_finite_forest_log_lambda_ratios s),
    actual_bc_finite_forest_log_lambda_pushforward]
  change ((angleVolume s).restrict U).map L = _
  rw [show U = L ⁻¹' (L '' U) from (Set.preimage_image_eq _ L.injective).symm,
    ←Measure.restrict_map hL.measurable hU,hL.map_eq,Set.image_comp]

end WP.V5.Brownian.BC.FiniteForestGeometry
