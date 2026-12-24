import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.NormalEigen

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Finset
open scoped NNReal ENNReal Topology
namespace WP.V5.Spectral.NetLowCount
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal

/-- Exact actual L2 Gram expansion; no spectral premise. -/
theorem combination_integral_gram {I : Type*} [Fintype I] [DecidableEq I]
    (X : ProperPointedMeasured) [CompactSpace X] (f : I→C(X,ℝ)) (c d : I→ℝ) :
    (∫ x, (Fintype.linearCombination ℝ f c) x*(Fintype.linearCombination ℝ f d) x ∂X.measure) =
      ∑ i : I, ∑ j : I, c i*d j*(∫ x, f i x*f j x ∂X.measure) := by
  have hi (i j : I) : Integrable (fun x => f i x*f j x) X.measure :=
    continuous_integrable X.measure ⟨_,(f i).continuous.mul (f j).continuous⟩
  calc
    _ = ∫ x, ∑ i : I, ∑ j : I, c i*d j*(f i x*f j x) ∂X.measure := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        simp only [Fintype.linearCombination_apply,ContinuousMap.sum_apply,
          ContinuousMap.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = _ := by
      rw [integral_finsetSum univ (fun i _ => integrable_finsetSum univ (fun j _ => (hi i j).const_mul _))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum univ (fun j _ => (hi i j).const_mul _)]
      simp_rw [integral_const_mul]

/-- Green and the actual PDE equation determine the entire energy matrix of
an orthonormal family, including repeated eigenvalues. -/
theorem eigen_gradient_matrix (hGreen : CompactConformalGreenTarget)
    {I : Type*} [Fintype I] [DecidableEq I] (X : ProperPointedMeasured) [CompactSpace X]
    (G : ConformalRealization X) (f : I→C(X,ℝ)) (hf : ∀ i, IsSmoothRealFunction X G (f i))
    (lam : I→ℝ) (hEigen : ∀ i x, positiveLaplacianValue X G (f i) x=lam i*f i x)
    (hOrth : ∀ i j, (∫ x, f i x*f j x ∂X.measure) = if i=j then 1 else 0) (i j : I) :
    (∫ x, gradientPairDensity X G (f i) (f j) x ∂X.measure) = if i=j then lam i else 0 := by
  classical
  rw [(hGreen X G (f i) (f j) (hf i) (hf j)).2.2]
  calc
    _ = ∫ x, lam j*(f i x*f j x) ∂X.measure := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by dsimp only;rw [hEigen j x];ring
    _ = lam j*(if i=j then 1 else 0) := by rw [integral_const_mul,hOrth]
    _ = _ := by split_ifs with hh <;> simp_all

/-- The actual gradient of a finite eigen-combination has exactly its spectral
quadratic energy. This is a proof, not an interface energy-equality field. -/
theorem eigen_combination_energy (hGreen : CompactConformalGreenTarget)
    {I : Type*} [Fintype I] [DecidableEq I] (X : ProperPointedMeasured) [CompactSpace X]
    (G : ConformalRealization X) (f : I→C(X,ℝ)) (hf : ∀ i, IsSmoothRealFunction X G (f i))
    (lam : I→ℝ) (hEigen : ∀ i x, positiveLaplacianValue X G (f i) x=lam i*f i x)
    (hOrth : ∀ i j, (∫ x, f i x*f j x ∂X.measure) = if i=j then 1 else 0) (c : I→ℝ) :
    (∫ x, gradientPairDensity X G (Fintype.linearCombination ℝ f c)
      (Fintype.linearCombination ℝ f c) x ∂X.measure) = ∑ i : I, lam i*(c i)^2 := by
  classical
  have hi (i j : I) : Integrable (gradientPairDensity X G (f i) (f j)) X.measure :=
    (hGreen X G (f i) (f j) (hf i) (hf j)).1
  calc
    _ = ∫ x, ∑ i : I, ∑ j : I, c i*c j*gradientPairDensity X G (f i) (f j) x ∂X.measure :=
      integral_congr_ae (ae_of_all _ fun x => gradient_finite_combination X G f hf c c x)
    _ = ∑ i : I, ∑ j : I, c i*c j*(∫ x, gradientPairDensity X G (f i) (f j) x ∂X.measure) := by
      rw [integral_finsetSum univ (fun i _ => integrable_finsetSum univ (fun j _ => (hi i j).const_mul _))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum univ (fun j _ => (hi i j).const_mul _)]
      simp_rw [integral_const_mul]
    _ = _ := by
      simp_rw [eigen_gradient_matrix hGreen X G f hf lam hEigen hOrth]
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      ring

/-- Exact norm of the same actual finite orthonormal combination. -/
theorem orthonormal_combination_mass {I : Type*} [Fintype I] [DecidableEq I]
    (X : ProperPointedMeasured) [CompactSpace X] (f : I→C(X,ℝ))
    (hOrth : ∀ i j, (∫ x, f i x*f j x ∂X.measure) = if i=j then 1 else 0) (c : I→ℝ) :
    (∫ x, ((Fintype.linearCombination ℝ f c) x)^2 ∂X.measure)=∑ i : I, (c i)^2 := by
  classical
  simp_rw [pow_two]
  rw [combination_integral_gram X f c c]
  simp_rw [hOrth]
  simp

end WP.V5.Spectral.NetLowCount
