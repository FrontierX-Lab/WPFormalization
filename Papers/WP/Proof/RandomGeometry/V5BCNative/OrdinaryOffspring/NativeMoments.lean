import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.NativeProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Bornology

/-! Own integration and polynomial-moment consequences on the SAME actual
cut-root measure and full marked native q. No such consequence is a classical
Source field. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot RedSlots CutRootComparison

theorem cutRoot_degree_lintegral (F : ℕ → ℝ≥0∞) :
    (∫⁻ d : RootBlobSeed, F (blackPorts d.1) ∂cutRootMeasure) =
      ∑' k : ℕ, F (k+1)*rawOffspringWeight k := by
  have hF : Measurable F := measurable_of_countable F
  calc
    _ = ∫⁻ K : ℕ, F K ∂cutRootDegreeMeasure :=
      (lintegral_map hF measurable_blackPortsSeed).symm
    _ = ∫⁻ K : ℕ, F K ∂Measure.sum (fun K => cutRootDegreeMeasure {K} • Measure.dirac K) := by
      rw [Measure.sum_smul_dirac]
    _ = ∑' K : ℕ, F K*cutRootDegreeMeasure {K} := by
      rw [lintegral_sum_measure]
      simp only [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,mul_comm]
    _ = F 0*cutRootDegreeMeasure {0}+∑' k : ℕ, F (k+1)*cutRootDegreeMeasure {k+1} :=
      tsum_eq_zero_add' (ENNReal.summable (f := fun k : ℕ => F (k+1)*cutRootDegreeMeasure {k+1}))
    _ = _ := by simp only [cutRootDegreeMeasure_zero_atom,cutRootDegreeMeasure_succ_atom,mul_zero,zero_add]

theorem cutRoot_exponential_moment : ∃ δ : ℝ, 0<δ ∧
    (∫⁻ d : RootBlobSeed, ENNReal.ofReal (Real.exp (δ*((blackPorts d.1-1:ℕ):ℝ))) ∂cutRootMeasure) ≠ ∞ := by
  obtain ⟨δ,hδ,hfinite⟩ := original_offspring_exponential_moment
  refine ⟨δ,hδ,?_⟩
  rw [cutRoot_degree_lintegral (fun K => ENNReal.ofReal (Real.exp (δ*((K-1:ℕ):ℝ))))]
  simpa only [Nat.add_sub_cancel] using hfinite

theorem shifted_rpow_exp_bound (r δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ k : ℕ, ((k+1:ℕ):ℝ)^r ≤ C*Real.exp (δ*(k:ℝ)) := by
  have hN : Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hu : Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)^r*Real.exp (-δ*((k+1:ℕ):ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r δ hδ).comp hN
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ hu).bddAbove
  let D : ℝ := max C 0+1
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨D*Real.exp δ,mul_pos hD (Real.exp_pos _),?_⟩
  intro k
  have hk : ((k+1:ℕ):ℝ)^r*Real.exp (-δ*((k+1:ℕ):ℝ)) ≤ D :=
    (hC (mem_range_self k)).trans (by dsimp [D]; linarith [le_max_left C 0])
  calc
    ((k+1:ℕ):ℝ)^r = (((k+1:ℕ):ℝ)^r*Real.exp (-δ*((k+1:ℕ):ℝ)))*
        Real.exp (δ*((k+1:ℕ):ℝ)) := by
      rw [mul_assoc,←Real.exp_add]
      ring_nf
      simp
    _ ≤ D*Real.exp (δ*((k+1:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le
    _ = (D*Real.exp δ)*Real.exp (δ*(k:ℝ)) := by
      rw [mul_assoc,←Real.exp_add,Nat.cast_add,Nat.cast_one]
      congr 2
      ring

theorem cutRoot_rpow_moment_ne_top (r : ℝ) :
    (∫⁻ d : RootBlobSeed, ENNReal.ofReal ((blackPorts d.1:ℝ)^r) ∂cutRootMeasure) ≠ ∞ := by
  obtain ⟨δ,hδ,hfinite⟩ := original_offspring_exponential_moment
  obtain ⟨C,hC,hbound⟩ := shifted_rpow_exp_bound r δ hδ
  rw [cutRoot_degree_lintegral (fun K => ENNReal.ofReal ((K:ℝ)^r))]
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite)
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  rw [←mul_assoc,←ENNReal.ofReal_mul hC.le]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hbound k)) (by positivity)

theorem native_rootFiveHalves_ne_top : RootEnvelope.rootFiveHalvesMoment ≠ ∞ :=
  actual_rootFiveHalves_ne_top_of_cutRoot (cutRoot_rpow_moment_ne_top ((5:ℝ)/2))

theorem native_expectedChildren_ne_top : expectedChildren ≠ ∞ :=
  actual_expectedChildren_ne_top_of_cutRoot (cutRoot_rpow_moment_ne_top ((5:ℝ)/2))

end WP.V5.Brownian.BC.OrdinaryOffspring
