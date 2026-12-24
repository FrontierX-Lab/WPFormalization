import Papers.WP.Proof.Geometry.ConcreteLineConnectionSmooth

/-! Actual global curvature for any genuine smooth complex-compatible connection
on the unchanged O(1). Its de Rham class and true normalized integral are
independent of the connection. No integral topological Chern class is asserted. -/
noncomputable section
open scoped ContDiff Manifold Topology
namespace WP.Geometry.LineConnection
open ProjectiveNodal ProjectiveLineBundle ProjectiveDeRham ProjectiveStokes FubiniStudy
open ConformalChern Bundle Set ContinuousAlternatingMap MeasureTheory

theorem fubiniStudy_connectionChartForm (i : Bool) :
    connectionChartForm hyperplaneCovariantDerivative i = connectionForm := by
  funext z
  apply ContinuousAlternatingMap.ext
  intro v
  exact connectionChartLinear_fubiniStudy i z (v 0)

/-- The global form whose real-chart pullbacks below are proved to be the
actual differential commutators of D. -/
def actualCurvature (D : Connection) (hD : ComplexCompatible D)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] : atlasForms 2 :=
  curvatureAtlas + atlasDifferential 1
    (differenceAtlas D hyperplaneCovariantDerivative hD fubiniStudy_complexCompatible)

theorem actualCurvature_pullback (D : Connection) (hD : ComplexCompatible D)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] (i : Bool) (z : ℂ) :
    globalTensorPatchPullback (actualCurvature D hD) i z =
      extDeriv (connectionChartForm D i) z := by
  have h := differenceAtlas_exterior_actual_pullback D hyperplaneCovariantDerivative
    hD fubiniStudy_complexCompatible i z
  rw [globalTensorPatchPullback_eq,fubiniStudy_connectionChartForm] at h
  rw [globalTensorPatchPullback_eq]
  change extDeriv connectionForm z +
    ((atlasDifferential 1 (differenceAtlas D hyperplaneCovariantDerivative hD
      fubiniStudy_complexCompatible)).val i).val z = _
  rw [h]
  abel

theorem actualCurvature_commutator (D : Connection) (hD : ComplexCompatible D)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    (i : Bool) (s : ℂ → ℂ) (hs : ContDiff ℝ 2 s) (z v w : ℂ) :
    localOperator D i (fun q => localOperator D i s q w) z v -
      localOperator D i (fun q => localOperator D i s q v) z w =
      globalTensorPatchPullback (actualCurvature D hD) i z ![v,w] * s z := by
  rw [actualCurvature_pullback]
  exact localOperator_commutator D i s hs z v w

theorem actualCurvature_on_original_fiber (D : Connection) (hD : ComplexCompatible D)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    (i : Bool) (s : ∀ p, HyperplaneFiber p) (p : PLine) (hp : p ∈ (lineChart i).source)
    (hs : ContDiff ℝ 2 (hyperplaneLocalCoefficient i s))
    (v w : TangentSpace projectiveRealModel p) :
    hyperplaneFiberEquiv i p hp (globalTensor (actualCurvature D hD) p ![v,w] • s p) =
      localOperator D i
        (fun q => localOperator D i (hyperplaneLocalCoefficient i s) q
          (mvfderiv projectiveRealModel (lineChart i) p w)) (lineChart i p)
          (mvfderiv projectiveRealModel (lineChart i) p v) -
      localOperator D i
        (fun q => localOperator D i (hyperplaneLocalCoefficient i s) q
          (mvfderiv projectiveRealModel (lineChart i) p v)) (lineChart i p)
          (mvfderiv projectiveRealModel (lineChart i) p w) := by
  rw [actualCurvature_commutator D hD i _ hs, globalTensorPatchPullback_eq,
    (hyperplaneFiberEquiv i p hp).map_smul,smul_eq_mul,globalTensor_eq_chart _ i p hp]
  have he : pointPatch i (lineChart i p) = p := (lineChart i).left_inv hp
  simp only [hyperplaneLocalCoefficient,Function.comp_apply,he,
    hyperplaneSectionCoefficient_eq i s p hp,tensorInChart,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 2
  funext k
  fin_cases k <;> rfl

theorem actualCurvature_fubiniStudy :
    actualCurvature hyperplaneCovariantDerivative fubiniStudy_complexCompatible = curvatureAtlas := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext z
  rw [←globalTensorPatchPullback_eq,actualCurvature_pullback,fubiniStudy_connectionChartForm]
  rfl

theorem actualCurvature_conformal (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) :
    actualCurvature (conformalCovariantDerivative φ hφ) (conformal_complexCompatible φ hφ) =
      conformalCurvature φ hφ := by
  unfold actualCurvature
  rw [conformal_actual_difference]
  rfl

/-- The form is determined by the actual local commutators, independently
of the reference connection used in the construction. -/
theorem actualCurvature_unique (D : Connection) (hD : ComplexCompatible D)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] (β : atlasForms 2)
    (hβ : ∀ (i : Bool) (s : ℂ → ℂ), ContDiff ℝ 2 s → ∀ z v w : ℂ,
      localOperator D i (fun q => localOperator D i s q w) z v -
        localOperator D i (fun q => localOperator D i s q v) z w =
        globalTensorPatchPullback β i z ![v,w] * s z) :
    β = actualCurvature D hD := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext z
  apply ContinuousAlternatingMap.ext
  intro v
  have h := (hβ i (fun _ => 1) contDiff_const z (v 0) (v 1)).symm.trans
    (actualCurvature_commutator D hD i (fun _ => 1) contDiff_const z (v 0) (v 1))
  simp only [mul_one,globalTensorPatchPullback_eq] at h
  have hv : v = ![v 0,v 1] := by
    funext k
    fin_cases k <;> rfl
  rw [hv]
  exact h

theorem actualCurvature_difference (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative E ∞] :
    actualCurvature D hD - actualCurvature E hE =
      atlasDifferential 1 (differenceAtlas D E hD hE) := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext z
  change ((actualCurvature D hD).val i).val z - ((actualCurvature E hE).val i).val z = _
  rw [←globalTensorPatchPullback_eq,←globalTensorPatchPullback_eq,
    actualCurvature_pullback,actualCurvature_pullback]
  exact (differenceAtlas_exterior_actual_pullback D E hD hE i z).symm.trans
    (globalTensorPatchPullback_eq _ i z)

theorem actualCurvature_same_class (D : Connection) (hD : ComplexCompatible D)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] :
    twoClass (actualCurvature D hD) = curvatureClass := by
  apply (twoClass_eq_iff _ _).2
  refine ⟨differenceAtlas D hyperplaneCovariantDerivative hD fubiniStudy_complexCompatible, ?_⟩
  simp [actualCurvature]

theorem actualCurvature_normalized_pairing (D : Connection) (hD : ComplexCompatible D)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] :
    normalizedPairing (twoClass (actualCurvature D hD)) = 1 := by
  rw [actualCurvature_same_class]
  exact normalizedPairing_curvatureClass

theorem actualCurvature_integrable (D : Connection) (hD : ComplexCompatible D)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] (i : Bool) :
    Integrable (fun z : ℂ => Complex.I / (2 * Real.pi) *
      globalTensorPatchPullback (actualCurvature D hD) i z ![1,Complex.I]) := by
  simp_rw [globalTensorPatchPullback_eq]
  exact (formDensity_either_integrable (actualCurvature D hD) i).const_mul _

/-- The actual Bochner integral on either full chart, with no added decay or
integrability premise. Smoothness on the original compact line supplies it. -/
theorem actualCurvature_integral (D : Connection) (hD : ComplexCompatible D)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] (i : Bool) :
    (∫ z : ℂ, Complex.I / (2 * Real.pi) *
      globalTensorPatchPullback (actualCurvature D hD) i z ![1,Complex.I]) = 1 := by
  simp_rw [globalTensorPatchPullback_eq]
  rw [integral_const_mul]
  change Complex.I / (2 * Real.pi) *
    (∫ z : ℂ, formDensity (actualCurvature D hD) i z) = 1
  rw [←projectiveIntegral_eq_either_chart]
  exact actualCurvature_normalized_pairing D hD

theorem actualCurvature_class_nonzero (D : Connection) (hD : ComplexCompatible D)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] :
    twoClass (actualCurvature D hD) ≠ 0 := by
  rw [actualCurvature_same_class]
  exact curvatureClass_ne_zero

end WP.Geometry.LineConnection
