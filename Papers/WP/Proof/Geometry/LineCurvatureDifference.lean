import Papers.WP.Proof.Geometry.GeneralLineCommutator

/-! The exact global exterior derivative of the actual difference one-form
is the difference of the actual coordinate curvature commutators. -/
noncomputable section
open scoped ContDiff Manifold Topology
namespace WP.Geometry.LineConnection
open ProjectiveNodal ProjectiveLineBundle ProjectiveDeRham FubiniStudy
open Bundle Set ContinuousAlternatingMap

def connectionChartForm (D : Connection) (i : Bool) : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  scalarForm (connectionChartLinear D i)

theorem connectionChartForm_smooth (D : Connection)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] (i : Bool) :
    ContDiff ℝ ∞ (connectionChartForm D i) :=
  scalarForm_smooth _ (connectionChartLinear_smooth D i)

theorem differenceChartForm_eq_sub (D E : Connection) (i : Bool) :
    differenceChartForm D E i = connectionChartForm D i - connectionChartForm E i := by
  funext z
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem differenceAtlas_exterior_actual_pullback (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative E ∞] (i : Bool) (z : ℂ) :
    globalTensorPatchPullback (atlasDifferential 1 (differenceAtlas D E hD hE)) i z =
      extDeriv (connectionChartForm D i) z - extDeriv (connectionChartForm E i) z := by
  rw [globalTensorPatchPullback_eq]
  change extDeriv (differenceChartForm D E i) z = _
  rw [differenceChartForm_eq_sub]
  let a : SmoothForms.smoothForms ℂ ℂ 1 :=
    ⟨connectionChartForm D i,connectionChartForm_smooth D i⟩
  let b : SmoothForms.smoothForms ℂ ℂ 1 :=
    ⟨connectionChartForm E i,connectionChartForm_smooth E i⟩
  exact congrArg (fun (form : SmoothForms.smoothForms ℂ ℂ 2) => form.val z)
    ((SmoothForms.differential ℂ ℂ 1).map_sub a b)

theorem localOperator_commutator (D : Connection)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    (i : Bool) (s : ℂ → ℂ) (hs : ContDiff ℝ 2 s) (z v w : ℂ) :
    localOperator D i (fun q => localOperator D i s q w) z v -
      localOperator D i (fun q => localOperator D i s q v) z w =
      extDeriv (connectionChartForm D i) z ![v,w] * s z :=
  scalarOperator_commutator _ s (connectionChartLinear_smooth D i) hs z v w

/-- The true C² coordinate commutator difference is the pullback of the exact
GLOBAL form dα, where α was constructed from the two actual connections. -/
theorem curvatureDifference_coordinate_commutator (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative E ∞]
    (i : Bool) (s : ℂ → ℂ) (hs : ContDiff ℝ 2 s) (z v w : ℂ) :
    (localOperator D i (fun q => localOperator D i s q w) z v -
      localOperator D i (fun q => localOperator D i s q v) z w) -
      (localOperator E i (fun q => localOperator E i s q w) z v -
        localOperator E i (fun q => localOperator E i s q v) z w) =
      globalTensorPatchPullback (atlasDifferential 1 (differenceAtlas D E hD hE)) i z ![v,w] * s z := by
  rw [localOperator_commutator D i s hs,localOperator_commutator E i s hs,
    differenceAtlas_exterior_actual_pullback]
  change _ = (extDeriv (connectionChartForm D i) z ![v,w] -
    extDeriv (connectionChartForm E i) z ![v,w]) * s z
  ring

/-- The same comparison on the original line fiber and actual tangent vectors.
The coordinate directions are held constant for the two commutators. -/
theorem curvatureDifference_actual_fiber (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative E ∞]
    (i : Bool) (s : ∀ p, HyperplaneFiber p) (p : PLine) (hp : p ∈ (lineChart i).source)
    (hs : ContDiff ℝ 2 (hyperplaneLocalCoefficient i s))
    (v w : TangentSpace projectiveRealModel p) :
    hyperplaneFiberEquiv i p hp
      (globalTensor (atlasDifferential 1 (differenceAtlas D E hD hE)) p ![v,w] • s p) =
      (localOperator D i
        (fun q => localOperator D i (hyperplaneLocalCoefficient i s) q
          (mvfderiv projectiveRealModel (lineChart i) p w)) (lineChart i p)
          (mvfderiv projectiveRealModel (lineChart i) p v) -
       localOperator D i
        (fun q => localOperator D i (hyperplaneLocalCoefficient i s) q
          (mvfderiv projectiveRealModel (lineChart i) p v)) (lineChart i p)
          (mvfderiv projectiveRealModel (lineChart i) p w)) -
      (localOperator E i
        (fun q => localOperator E i (hyperplaneLocalCoefficient i s) q
          (mvfderiv projectiveRealModel (lineChart i) p w)) (lineChart i p)
          (mvfderiv projectiveRealModel (lineChart i) p v) -
       localOperator E i
        (fun q => localOperator E i (hyperplaneLocalCoefficient i s) q
          (mvfderiv projectiveRealModel (lineChart i) p v)) (lineChart i p)
          (mvfderiv projectiveRealModel (lineChart i) p w)) := by
  rw [curvatureDifference_coordinate_commutator D E hD hE i _ hs,
    globalTensorPatchPullback_eq, (hyperplaneFiberEquiv i p hp).map_smul, smul_eq_mul,
    globalTensor_eq_chart _ i p hp]
  have he : pointPatch i (lineChart i p) = p := (lineChart i).left_inv hp
  simp only [hyperplaneLocalCoefficient, Function.comp_apply,he,
    hyperplaneSectionCoefficient_eq i s p hp,tensorInChart,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 2
  funext k
  fin_cases k <;> rfl

/-- The curvature difference has zero class in the same actual de Rham quotient. -/
theorem curvatureDifference_class_zero (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative E ∞] :
    twoClass (atlasDifferential 1 (differenceAtlas D E hD hE)) = 0 :=
  (twoClass_eq_zero_iff _).mpr ⟨differenceAtlas D E hD hE,rfl⟩

end WP.Geometry.LineConnection
