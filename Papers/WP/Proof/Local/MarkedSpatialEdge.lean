import Papers.WP.Proof.Local.MarkedSpatialMoments
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinarySpatialVariance

/-! Preserve both offspring coordinates in the size-biased law. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Function

namespace WP.V5.Brownian.BC.OrdinaryOffspring
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

private theorem cancel_weight {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (A : Set X) :
    μ A • ((μ A)⁻¹ • μ.restrict A) = μ.restrict A := by
  by_cases h : μ A = 0
  · simp [h, Measure.restrict_eq_zero.mpr h]
  rw [smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_smul]

theorem degree_split_marked (k : ℕ) :
    actualAlternatingOffspringLaw false {k} • actualAlternatingDisplacementLaw false k =
    Measure.sum fun b : ℕ =>
      ordinaryMarkedOffspringWeight (k,b) • actualMarkedOrdinaryDisplacementLaw (k,b) := by
  let μ := (criticalTreeMeasure (Real.pi / 2)).map ordinaryRootReadout
  let : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  let : IsFiniteMeasure μ := inferInstance
  let D := ordinaryRootDisplacementVector k
  have hD : Measurable D := measurable_ordinaryRootDisplacementVector _
  let S (b : ℕ) := ordinaryRootOffspringMarkSet (k,b)
  let A := ordinaryRootOffspringCountSet k
  have hd : Pairwise (Disjoint on S) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun r hr hs => hab (congrArg Prod.snd
      ((show ordinaryRootDegreeMark r.1 = (k,a) from hr).symm.trans hs))
  have hU : (⋃ b, S b) = A := by
    ext r
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨b,hb⟩
      exact congrArg Prod.fst (show ordinaryRootDegreeMark r.1 = (k,b) from hb)
    · intro hr
      exact ⟨(ordinaryRootDegreeMark r.1).2, Prod.ext hr rfl⟩
  have hμ : μ.restrict A = Measure.sum fun b => μ.restrict (S b) := by
    rw [← Measure.restrict_iUnion hd (fun b => measurableSet_ordinaryRootOffspringMarkSet (k,b)),hU]
  have hp : actualAlternatingOffspringLaw false {k} = μ A := by
    let F (r : OrdinaryRootForest) := (ordinaryRootBlackOrder r.1).length
    have hF : Measurable F := by
      apply WP.V5.BC.measurable_sigma_sections
      intro r
      change Measurable (fun _ => (ordinaryRootBlackOrder r).length)
      exact measurable_const
    exact Measure.map_apply hF (measurableSet_singleton k)
  rw [hp]
  change μ A • (((μ A)⁻¹ • μ.restrict A).map D) = _
  rw [← Measure.map_smul _ hD.aemeasurable,cancel_weight,hμ,Measure.map_sum hD.aemeasurable]
  apply congrArg Measure.sum
  funext b
  rw [← ordinaryRootOffspringMarkSet_mass (k,b)]
  change (μ.restrict (S b)).map D = μ (S b) • (((μ (S b))⁻¹ • μ.restrict (S b)).map D)
  rw [← Measure.map_smul _ hD.aemeasurable,cancel_weight]


theorem kesten_marked_rank_integral {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ d, f (actualBlackMutantPhysicalLabelIncrement d) ∂blackMutantRootMeasure) =
      ∑' k : ℕ, ∑' b : ℕ, ordinaryMarkedOffspringWeight (k,b) *
        ∑ j : Fin k, ∫⁻ x, f (x j) ∂actualMarkedOrdinaryDisplacementLaw (k,b) := by
  rw [actualBlackKestenLabel_lintegral_eq_spatialRank_sum hf]
  apply tsum_congr
  intro k
  have h (j : Fin k) : Measurable (fun x : Fin k → ℝ => f (x j)) :=
    hf.comp (measurable_pi_apply j)
  rw [← lintegral_finsetSum _ (fun j _ => h j)]
  rw [← smul_eq_mul,← lintegral_smul_measure,degree_split_marked,lintegral_sum_measure]
  apply tsum_congr
  intro b
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_finsetSum _ (fun j _ => h j)]

theorem kesten_marked_rank_variance :
    actualBlackKestenLabelSecondMoment =
      ∑' k : ℕ, ∑' b : ℕ, ordinaryMarkedOffspringWeight (k,b) *
        ∑ j : Fin k, ∫⁻ x, ENNReal.ofReal ((x j) ^ 2)
          ∂actualMarkedOrdinaryDisplacementLaw (k,b) :=
  kesten_marked_rank_integral (ENNReal.measurable_ofReal.comp
    (measurable_id.pow_const (2 : ℕ)))

end WP.V5.Brownian.BC.OrdinaryOffspring
