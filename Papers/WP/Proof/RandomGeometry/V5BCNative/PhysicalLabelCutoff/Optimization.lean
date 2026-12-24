import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalLabelCutoff.Quantitative

/-! Actual source-scale optimization. This is an explicit measurable
coupling failure bound and actual measured-ball success, not a Borel law
or smooth-hyperbolic-structure theorem by definitional fiat. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace WP.V5.Brownian.BC.PhysicalLabelCutoff
open Common VertexRoot StarFactor RootPrefixGluing RootPrefixGeometry GrowingPrefixTV
open FiniteUniformRootMark FiniteAnySidePriorProposal SelectedChildJoint SelectedChildTipExtension
open ResidualChildPrefixKernel WholePrefixCoupling RawRootDecorationTV
open WP.Probability.SpineClassicalProposal WP.V5.Brownian.BC.Geometry

def twoThirds (α : ℝ) : ℝ := α^((2:ℝ)/3)

lemma twoThirds_pos (α : ℝ) (hα : 0<α) : 0<twoThirds α := Real.rpow_pos_of_pos hα _

lemma twoThirds_le_one (α : ℝ) (hα : 0≤α) (hα1 : α≤1) : twoThirds α≤1 :=
  Real.rpow_le_one hα hα1 (by norm_num)

lemma optimized_scalar (C σ α : ℝ) (hα : 0<α) :
    C*twoThirds α+Real.sqrt (2/Real.pi)*((6*α*(1/Real.sqrt (twoThirds α/2)))/σ)=
      (C+Real.sqrt (2/Real.pi)*(6*Real.sqrt 2/σ))*twoThirds α := by
  have hs : Real.sqrt (twoThirds α)=α^((1:ℝ)/3) := by
    unfold twoThirds
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hα.le]
    congr 1
    norm_num
  have he : α/Real.sqrt (twoThirds α)=twoThirds α := by
    rw [hs]
    calc
      α/α^((1:ℝ)/3)=α^(1:ℝ)/α^((1:ℝ)/3) := by rw [Real.rpow_one]
      _ = α^((1:ℝ)-1/3) := (Real.rpow_sub hα _ _).symm
      _ = twoThirds α := by unfold twoThirds;congr 1;norm_num
  rw [Real.sqrt_div (twoThirds_pos α hα).le,one_div_div]
  calc
    _ = C*twoThirds α+(Real.sqrt (2/Real.pi)*(6*Real.sqrt 2/σ))*(α/Real.sqrt (twoThirds α)) := by ring
    _ = _ := by rw [he];ring

/-- Actual original-Code/full-root/full-prefix coupling, with a uniform
C alpha^(2/3) failure bound and true physical measured-ball success.
N=k+1 is NONROOT size and the physical radius uses total n=k+2. -/
theorem actual_alpha_two_thirds_physical_ball_couplings :
    ∃ σ : ℝ,0<σ ∧ ∃ K : ℝ,0<K ∧
      ∀ (_F : ClassicalFiniteGeometrySource) (S : ClassicalSpineSource halfType)
        (α : ℝ) (hα : 0<α),α≤1 → ∃ Q : ℕ → Measure CodeJoined,
        (∀ k,IsProbabilityMeasure (Q k) ∧
          (Q k).map (fun p => p.1.1.1)=markedCodeLaw 0 (k+1) ∧
          (Q k).map (fun p => dropCode p.1)=tipForestLaw (k+2) ∧
          (Q k).map Prod.snd=(infiniteCompleteDecorationLaw.map Sum.inr).prod S.probability ∧
          (∀ᵐ p ∂Q k,FiniteMarkedForestRepresents p.1.1.1 p.1.1.2) ∧
          (∀ᵐ p ∂Q k,unmarkedTag p.1.2=selectedChildTag (jointCode (k+2) p.1.1.2)) ∧
          (Q k).real (originalMismatch (k+2) (floorSqrtDepth (twoThirds α) (k+2)))≤
            completeEventTV k+residualPrefixError (floorSqrtDepth (twoThirds α)) (k+2) ∧
          (∀ᵐ p ∂Q k,ForestCellSupport p.1.1.2 ∧ forestLeafCount p.1.1.2=k+2) ∧
          (∀ᵐ p ∂Q k,SampleBallComparison (k+2) (floorSqrtDepth (twoThirds α) (k+2)) p)) ∧
        ∀ (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
            (B : ℝ≥0 → ΩB → ℝ),IsBrownianReal B νB →
            ∀ Z : ΩB → Path,AEMeasurable Z νB →
              (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
              limsup (fun k : ℕ => (Q k).real (couplingFailure (twoThirds α) α (k+2))) atTop≤
                K*twoThirds α ∧
              ∀ᶠ k : ℕ in atTop,∀ᵐ p ∂Q k,p∉couplingFailure (twoThirds α) α (k+2) →
                BallMatch (α*Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)))
                  (mul_pos hα (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity)))) p := by
  obtain ⟨σ,hσ,C,hC,hcouple⟩ := actual_quantitative_physical_ball_couplings
  let K := C+Real.sqrt (2/Real.pi)*(6*Real.sqrt 2/σ)
  have hK : 0<K := add_pos_of_pos_of_nonneg hC (by positivity)
  refine ⟨σ,hσ,K,hK,?_⟩
  intro F S α hα hα1
  obtain ⟨Q,hQ,hs⟩ := hcouple F S (twoThirds α) (twoThirds_pos α hα) (twoThirds_le_one α hα.le hα1)
  refine ⟨Q,hQ,?_⟩
  intro ΩB _ νB _ B hB Z hZ hr
  obtain ⟨hf,hgood⟩ := hs α hα ΩB νB B hB Z hZ hr
  refine ⟨?_,hgood⟩
  exact hf.trans_eq (optimized_scalar C σ α hα)

end WP.V5.Brownian.BC.PhysicalLabelCutoff
