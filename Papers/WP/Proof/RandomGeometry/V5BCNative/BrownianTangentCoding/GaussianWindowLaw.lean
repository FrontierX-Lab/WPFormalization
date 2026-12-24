import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Mean and covariance identify the finite observations of the conditional
Gaussian label paths. This uses the actual finite projections in Mathlib. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace WP.V5.Brownian.TangentCoding

private theorem gaussian_euclidean_eq_of_coordinate_moments {ι : Type*} [Fintype ι]
    (μ ν : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] [IsGaussian ν]
    (hMean : ∀ i : ι, (∫ x, x i ∂μ) = ∫ x, x i ∂ν)
    (hCov : ∀ i j : ι, cov[fun x => x i,fun x => x j; μ] = cov[fun x => x i,fun x => x j; ν]) :
    μ = ν := by
  classical
  apply IsGaussian.ext
  · apply (EuclideanSpace.equiv ι ℝ).injective
    funext i
    change (EuclideanSpace.proj i) (∫ x, id x ∂μ) = (EuclideanSpace.proj i) (∫ x, id x ∂ν)
    rw [← ContinuousLinearMap.integral_comp_comm _ IsGaussian.integrable_id,
      ← ContinuousLinearMap.integral_comp_comm _ IsGaussian.integrable_id]
    exact hMean i
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
    have hCoord (i : ι) : (fun x : EuclideanSpace ℝ ι => ⟪(EuclideanSpace.basisFun ι ℝ).toBasis i, x⟫) =
        fun x => x i := by
      ext x
      simp [PiLp.inner_apply]
    rw [hCoord i,hCoord j]
    exact hCov i j

/-- A fixed finite set of observations of two Gaussian processes has the
same law when their means and pairwise covariances agree. -/
theorem gaussian_finite_law_eq_of_moments {ι Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (X : ι → Ω → ℝ) (Y : ι → Ω' → ℝ)
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y Q)
    (hMean : ∀ t, (∫ ω, X t ω ∂P) = ∫ ω, Y t ω ∂Q)
    (hCov : ∀ s t, cov[X s,X t; P] = cov[Y s,Y t; Q]) (I : Finset ι) :
    P.map (fun ω => I.restrict (X · ω)) = Q.map (fun ω => I.restrict (Y · ω)) := by
  let L := (EuclideanSpace.equiv I ℝ).symm
  let f (ω : Ω) := L (I.restrict (X · ω))
  let g (ω : Ω') := L (I.restrict (Y · ω))
  have hf : HasGaussianLaw f P := (hX.hasGaussianLaw I).map L.toContinuousLinearMap
  have hg : HasGaussianLaw g Q := (hY.hasGaussianLaw I).map L.toContinuousLinearMap
  let _ : IsGaussian (P.map f) := hf.isGaussian_map
  let _ : IsGaussian (Q.map g) := hg.isGaussian_map
  have hEval (i : I) : Measurable (fun x : EuclideanSpace ℝ I => x i) :=
    (EuclideanSpace.proj i).continuous.measurable
  have he : P.map f = Q.map g := by
    apply gaussian_euclidean_eq_of_coordinate_moments
    · intro i
      rw [integral_map hf.aemeasurable (hEval i).aestronglyMeasurable,
        integral_map hg.aemeasurable (hEval i).aestronglyMeasurable]
      exact hMean i
    · intro i j
      rw [covariance_map (hEval i).aestronglyMeasurable (hEval j).aestronglyMeasurable hf.aemeasurable,
        covariance_map (hEval i).aestronglyMeasurable (hEval j).aestronglyMeasurable hg.aemeasurable]
      exact hCov i j
  have hL : Measurable L.symm := L.symm.continuous.measurable
  have hMap := congrArg (Measure.map L.symm) he
  rw [AEMeasurable.map_map_of_aemeasurable hL.aemeasurable hf.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable hL.aemeasurable hg.aemeasurable] at hMap
  exact hMap

variable {K : Type*} [TopologicalSpace K]

private def readCoordinates (I : Finset K) (f : C(K,ℝ)) : I → ℝ :=
  I.restrict f

private theorem measurable_readCoordinates (I : Finset K) : Measurable (@readCoordinates K _ I) :=
  measurable_pi_iff.mpr fun i => ContinuousMap.measurable_eval i.val

private def continuousPathCylinders (K : Type*) [TopologicalSpace K] : Set (Set C(K,ℝ)) :=
  {S | ∃ (I : Finset K) (U : Set (I → ℝ)), MeasurableSet U ∧ S = readCoordinates I ⁻¹' U}

private theorem continuousPathCylinders_pi : IsPiSystem (continuousPathCylinders K) := by
  classical
  rintro _ ⟨I,U,hU,rfl⟩ _ ⟨J,V,hV,rfl⟩ _
  let rI (x : (I ∪ J : Finset K) → ℝ) (i : I) := x ⟨i,Finset.mem_union_left _ i.property⟩
  let rJ (x : (I ∪ J : Finset K) → ℝ) (j : J) := x ⟨j,Finset.mem_union_right _ j.property⟩
  have hI : Measurable rI := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hJ : Measurable rJ := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  refine ⟨I ∪ J, rI ⁻¹' U ∩ rJ ⁻¹' V, (hI hU).inter (hJ hV),?_⟩
  rfl

variable [SecondCountableTopology K] [LocallyCompactSpace K]

private theorem continuousPathCylinders_generate :
    borel C(K,ℝ) = MeasurableSpace.generateFrom (continuousPathCylinders K) := by
  classical
  apply le_antisymm
  · rw [ContinuousMap.borel_eq_iSup_comap_eval]
    apply iSup_le
    intro t
    rw [← measurable_iff_comap_le]
    intro S hS
    apply MeasurableSpace.measurableSet_generateFrom
    let I : Finset K := {t}
    let i : I := ⟨t,Finset.mem_singleton_self _⟩
    exact ⟨I,(fun x : I → ℝ => x i) ⁻¹' S,(measurable_pi_apply i) hS,rfl⟩
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨I,U,hU,rfl⟩
    exact measurable_readCoordinates I hU

/-- Continuous real path readouts of Gaussian processes have equal laws
when their coordinate means and covariances agree. -/
theorem gaussian_continuous_readout_law_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (X : Ω → C(K,ℝ)) (Y : Ω' → C(K,ℝ))
    (hX : Measurable X) (hY : Measurable Y)
    (hGX : IsGaussianProcess (fun t ω => X ω t) P)
    (hGY : IsGaussianProcess (fun t ω => Y ω t) Q)
    (hMean : ∀ t : K, (∫ ω, X ω t ∂P) = ∫ ω, Y ω t ∂Q)
    (hCov : ∀ s t : K, cov[fun ω => X ω s,fun ω => X ω t; P] =
      cov[fun ω => Y ω s,fun ω => Y ω t; Q]) :
    P.map X = Q.map Y := by
  let _ : IsProbabilityMeasure P := hGX.isProbabilityMeasure
  let _ : IsProbabilityMeasure Q := hGY.isProbabilityMeasure
  let _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (Q.map Y) := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  refine Measure.ext_of_generateFrom_of_cover continuousPathCylinders_generate
    (countable_singleton (univ : Set C(K,ℝ))) continuousPathCylinders_pi (by simp)
    (fun _ _ => measure_ne_top _ _) ?_ ?_
  · rintro _ (rfl : _ = univ) _ ⟨I,U,hU,rfl⟩
    rw [inter_univ,← Measure.map_apply (measurable_readCoordinates I) hU,
      ← Measure.map_apply (measurable_readCoordinates I) hU,
      Measure.map_map (measurable_readCoordinates I) hX,
      Measure.map_map (measurable_readCoordinates I) hY]
    have h := gaussian_finite_law_eq_of_moments P Q (fun (t : K) ω => X ω t) (fun t ω => Y ω t)
      hGX hGY hMean hCov I
    exact congrArg (fun η : Measure (I → ℝ) => η U) h
  · rintro _ (rfl : _ = univ)
    simp

end WP.V5.Brownian.TangentCoding
