import Papers.WP.Proof.Analysis.FormalAnalyticCoefficients
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# An actual analytic branch for the original implicit system

The convergent formal input is realized by its explicit multilinear sum.
Its coefficient Jacobian is identified exactly, and Mathlib's analytic inverse
theorem constructs a local analytic branch. Identifying the branch's Taylor
coefficients with the finite formal substitution remains a separate task.
-/

noncomputable section
namespace WP.Analysis
open Matrix Filter
open scoped Topology
set_option maxHeartbeats 1200000

/-- A Banach-space analytic map with an invertible strict derivative has a
locally analytic inverse. Both local inverse identities come from the same
open partial homeomorphism. -/
theorem exists_analytic_localInverse
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (a : E) (i : E ≃L[ℝ] F)
    (ha : AnalyticAt ℝ f a) (hd : HasStrictFDerivAt f i.toContinuousLinearMap a) :
    ∃ g : F → E, AnalyticAt ℝ g (f a) ∧ g (f a) = a ∧
      (∀ᶠ y in 𝓝 (f a), f (g y) = y) ∧ (∀ᶠ x in 𝓝 a, g (f x) = x) := by
  obtain ⟨p, hp⟩ := ha
  let R := hd.toOpenPartialHomeomorph f
  have hR : a ∈ R.source := hd.mem_toOpenPartialHomeomorph_source
  have hcoeff : p 1 = (continuousMultilinearCurryFin1 ℝ E F).symm i.toContinuousLinearMap := by
    apply (continuousMultilinearCurryFin1 ℝ E F).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hp.hasFDerivAt.unique hd.hasFDerivAt
  have hg : AnalyticAt ℝ R.symm (f a) :=
    (R.hasFPowerSeriesAt_symm hR hp hcoeff).analyticAt
  exact ⟨R.symm, hg, hd.localInverse_apply_image,
    hd.eventually_right_inverse, hd.eventually_left_inverse⟩

/-- The analytic residual map keeps the distinguished `t` coordinate and
subtracts the original analytic input in every unknown coordinate. -/
def implicitResidual {m : ℕ} (Φ : Fin m → MvPowerSeries (Option (Fin m)) ℝ)
    (x : Option (Fin m) → ℝ) : Option (Fin m) → ℝ
  | none => x none
  | some i => x (some i) - (formalMultilinearOfMv (Φ i)).sum x

/-- The exact derivative of the residual, expressed in original coefficients. -/
def implicitResidualDerivative {m : ℕ}
    (Φ : Fin m → MvPowerSeries (Option (Fin m)) ℝ) :
    (Option (Fin m) → ℝ) →L[ℝ] (Option (Fin m) → ℝ) :=
  ContinuousLinearMap.pi (fun s => match s with
    | none => ContinuousLinearMap.proj none
    | some i => ContinuousLinearMap.proj (some i) - mvCoefficientLinearMap (Φ i))

/-- Nonsingularity of the original unknown-variable Jacobian is exactly enough
for injectivity of the full residual derivative. -/
theorem implicitResidualDerivative_injective {m : ℕ}
    (Φ : Fin m → MvPowerSeries (Option (Fin m)) ℝ)
    (hjacobian : (implicitJacobian Φ).det ≠ 0) :
    Function.Injective (implicitResidualDerivative Φ) := by
  intro x y hxy
  have ht : x none = y none := congrFun hxy none
  have hv : (fun i => x (some i)) = (fun i => y (some i)) := by
    apply Matrix.mulVec_injective_of_det_ne_zero hjacobian
    rw [implicitJacobian, Matrix.sub_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.one_mulVec]
    funext i
    have h := congrFun hxy (some i)
    change x (some i) - mvCoefficientLinearMap (Φ i) x =
      y (some i) - mvCoefficientLinearMap (Φ i) y at h
    rw [mvCoefficientLinearMap_apply, mvCoefficientLinearMap_apply,
      Fintype.sum_option, Fintype.sum_option, ht] at h
    change x (some i) -
        (∑ l, MvPowerSeries.coeff (Finsupp.single (some l) 1) (Φ i) * x (some l)) =
      y (some i) -
        (∑ l, MvPowerSeries.coeff (Finsupp.single (some l) 1) (Φ i) * y (some l))
    linarith
  funext s
  cases s with
  | none => exact ht
  | some i => exact congrFun hv i

/-- The derivative is a genuine continuous linear equivalence, obtained from
its proved injectivity in the finite-dimensional space. -/
def implicitResidualEquiv {m : ℕ}
    (Φ : Fin m → MvPowerSeries (Option (Fin m)) ℝ)
    (hjacobian : (implicitJacobian Φ).det ≠ 0) :
    (Option (Fin m) → ℝ) ≃L[ℝ] (Option (Fin m) → ℝ) :=
  (LinearEquiv.ofInjectiveEndo (implicitResidualDerivative Φ).toLinearMap
    (implicitResidualDerivative_injective Φ hjacobian)).toContinuousLinearEquiv

/-- The original coefficient convergence gives analyticity of the actual
residual map. -/
theorem implicitResidual_analyticAt {m : ℕ}
    (Φ : Fin m → MvPowerSeries (Option (Fin m)) ℝ) (r : ℝ) (hr : 0 < r)
    (hconv : ∀ i, Summable (fun α => |MvPowerSeries.coeff α (Φ i)| * r ^ multiDegree α)) :
    AnalyticAt ℝ (implicitResidual Φ) 0 := by
  apply AnalyticAt.pi
  intro s
  cases s with
  | none =>
    exact (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Option (Fin m) => ℝ) none).analyticAt 0
  | some i =>
    exact ((ContinuousLinearMap.proj (R := ℝ) (some i)).analyticAt 0).sub
      (formalMultilinearOfMv_hasFPowerSeriesAt (Φ i) r hr (hconv i)).analyticAt

/-- The derivative of the actual analytic residual is the exact matrix used
in the registered implicit-function hypothesis. -/
theorem implicitResidual_hasStrictFDerivAt {m : ℕ}
    (Φ : Fin m → MvPowerSeries (Option (Fin m)) ℝ) (r : ℝ) (hr : 0 < r)
    (hconv : ∀ i, Summable (fun α => |MvPowerSeries.coeff α (Φ i)| * r ^ multiDegree α)) :
    HasStrictFDerivAt (implicitResidual Φ) (implicitResidualDerivative Φ) 0 := by
  apply hasStrictFDerivAt_pi.mpr
  intro s
  cases s with
  | none =>
    exact (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Option (Fin m) => ℝ) none).hasStrictFDerivAt
  | some i =>
    exact (ContinuousLinearMap.proj (R := ℝ) (some i)).hasStrictFDerivAt.sub
      (formalMultilinearOfMv_hasStrictFDerivAt (Φ i) r hr (hconv i))

/-- The zero-constant convention places the residual's base point at zero. -/
theorem implicitResidual_zero {m : ℕ}
    (Φ : Fin m → MvPowerSeries (Option (Fin m)) ℝ)
    (hzero : ∀ i, MvPowerSeries.coeff 0 (Φ i) = 0) (r : ℝ) (hr : 0 < r)
    (hconv : ∀ i, Summable (fun α => |MvPowerSeries.coeff α (Φ i)| * r ^ multiDegree α)) :
    implicitResidual Φ 0 = 0 := by
  funext s
  cases s with
  | none => rfl
  | some i => simp [implicitResidual, formalMultilinearOfMv_sum_zero (Φ i) r hr (hconv i), hzero]

/-- The line on which only the distinguished parameter coordinate is nonzero. -/
def implicitParameterLine (m : ℕ) : ℝ →L[ℝ] (Option (Fin m) → ℝ) :=
  ContinuousLinearMap.pi (fun s => match s with
    | none => ContinuousLinearMap.id ℝ ℝ
    | some _ => 0)

/-- An actual analytic implicit branch for every input allowed by the original
obligation. The first coordinate is the parameter `t`; all other coordinates
satisfy the original analytic equations. No formal-convergence conclusion is
claimed until the Taylor/substitution identification is supplied. -/
theorem exists_analytic_implicit_branch {m : ℕ}
    (Φ : Fin m → MvPowerSeries (Option (Fin m)) ℝ)
    (hzero : ∀ i, MvPowerSeries.coeff 0 (Φ i) = 0)
    (hconv : ∃ r : ℝ, 0 < r ∧ ∀ i,
      Summable (fun α => |MvPowerSeries.coeff α (Φ i)| * r ^ multiDegree α))
    (hjacobian : Matrix.det ((1 : Matrix (Fin m) (Fin m) ℝ) -
      Matrix.of (fun i l => MvPowerSeries.coeff (Finsupp.single (some l) 1) (Φ i))) ≠ 0) :
    ∃ z : ℝ → Option (Fin m) → ℝ,
      AnalyticAt ℝ z 0 ∧ z 0 = 0 ∧
      ∀ᶠ t in 𝓝 0, z t none = t ∧
        ∀ i, z t (some i) = (formalMultilinearOfMv (Φ i)).sum (z t) := by
  obtain ⟨r, hr, hΦ⟩ := hconv
  have hzeroF := implicitResidual_zero Φ hzero r hr hΦ
  have hd : HasStrictFDerivAt (implicitResidual Φ)
      (implicitResidualEquiv Φ hjacobian).toContinuousLinearMap 0 :=
    implicitResidual_hasStrictFDerivAt Φ r hr hΦ
  obtain ⟨g, hga, hg0, hgr, _⟩ := exists_analytic_localInverse (implicitResidual Φ) 0
    (implicitResidualEquiv Φ hjacobian) (implicitResidual_analyticAt Φ r hr hΦ) hd
  rw [hzeroF] at hga hg0 hgr
  let z := fun t => g (implicitParameterLine m t)
  refine ⟨z, ?_, ?_, ?_⟩
  · have hga' : AnalyticAt ℝ g (implicitParameterLine m 0) := by simpa using hga
    exact hga'.comp ((implicitParameterLine m).analyticAt 0)
  · simpa [z] using hg0
  · have hline : Filter.Tendsto (implicitParameterLine m) (𝓝 0) (𝓝 0) :=
      (implicitParameterLine m).continuous.tendsto' _ _ (map_zero _)
    filter_upwards [hline.eventually hgr] with t ht
    have ht0 := congrFun ht none
    have hti (i : Fin m) := congrFun ht (some i)
    refine ⟨ht0, ?_⟩
    intro i
    have hi : z t (some i) - (formalMultilinearOfMv (Φ i)).sum (z t) = 0 := hti i
    exact sub_eq_zero.mp hi

end WP.Analysis
