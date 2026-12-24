import Papers.WP.Proof.Geometry.ProjectivePartial
import Papers.WP.Proof.Geometry.HyperplaneComplexConnection

/-! A concrete connection on the same actual dual tautological bundle for each
smooth conformal change of its Hermitian metric. -/

noncomputable section
open scoped ContDiff Topology Manifold ComplexConjugate
open ContinuousAlternatingMap

namespace WP.Geometry.ConformalChern
open ProjectiveNodal ProjectiveLineBundle ProjectiveDeRham FubiniStudy

def conformalPairing (φ : PLine → ℝ) (p : PLine) (u v : HyperplaneFiber p) : ℂ :=
  Real.exp (φ p) • hyperplanePairing p u v

theorem conformalPairing_self_pos (φ : PLine → ℝ) (p : PLine)
    (v : HyperplaneFiber p) (hv : v ≠ 0) : 0 < (conformalPairing φ p v v).re := by
  simp only [conformalPairing, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos (Real.exp_pos _) (hyperplanePairing_self_pos p v hv)

theorem conformalPairing_conj_symm (φ : PLine → ℝ) (p : PLine)
    (u v : HyperplaneFiber p) :
    conj (conformalPairing φ p u v) = conformalPairing φ p v u := by
  simp only [conformalPairing, Complex.real_smul, map_mul, Complex.conj_ofReal,
    hyperplanePairing_conj_symm]

theorem conformalPairing_linear_right (φ : PLine → ℝ) (p : PLine)
    (u v w : HyperplaneFiber p) (a b : ℂ) :
    conformalPairing φ p u (a • v + b • w) =
      a * conformalPairing φ p u v + b * conformalPairing φ p u w := by
  simp only [conformalPairing, hyperplanePairing_linear_right, Complex.real_smul]
  ring

def partialAt (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) (p : PLine) :
    TangentSpace projectiveRealModel p →L[ℝ] ℂ :=
  (ofSubsingleton ℝ (TangentSpace projectiveRealModel p) ℂ
    (0 : Fin 1)).symm (globalTensor (projectivePartial φ hφ) p)

theorem partialAt_eq_chart (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) (i : Bool) (p : PLine)
    (hp : p ∈ (lineChart i).source) (v : TangentSpace projectiveRealModel p) :
    partialAt φ hφ p v = partialDifferential (scalarChart φ i) (lineChart i p)
      (mvfderiv projectiveRealModel (lineChart i) p v) := by
  unfold partialAt
  rw [globalTensor_eq_chart _ i p hp]
  rfl

def partialEndomorphismForm (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) (p : PLine) :
    HyperplaneFiber p →L[ℝ] TangentSpace projectiveRealModel p →L[ℝ] HyperplaneFiber p := by
  letI : NormedAddCommGroup (TangentSpace projectiveRealModel p) :=
    inferInstanceAs (NormedAddCommGroup ℂ)
  letI : NormedSpace ℝ (TangentSpace projectiveRealModel p) :=
    inferInstanceAs (NormedSpace ℝ ℂ)
  exact ((ContinuousLinearMap.lsmul ℝ ℂ :
    ℂ →L[ℝ] HyperplaneFiber p →L[ℝ] HyperplaneFiber p).comp (partialAt φ hφ p)).flip

/-- Mathlib's actual bundled connection, formed by adding the proved global
`(1,0)` form as scalar endomorphisms of the original O(1) fibers. -/
def conformalCovariantDerivative (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) :
    CovariantDerivative projectiveRealModel hyperplaneModel HyperplaneFiber :=
  hyperplaneCovariantDerivative.addOneForm (partialEndomorphismForm φ hφ)

theorem conformalCovariantDerivative_apply (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ)
    (s : ∀ p, HyperplaneFiber p) (p : PLine) (v : TangentSpace projectiveRealModel p) :
    conformalCovariantDerivative φ hφ s p v =
      hyperplaneCovariantDerivative s p v + partialAt φ hφ p v • s p := rfl

theorem conformalCovariantDerivative_local (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) (i : Bool)
    (s : ∀ p, HyperplaneFiber p) (p : PLine) (hp : p ∈ (lineChart i).source)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p) (v : TangentSpace projectiveRealModel p) :
    hyperplaneFiberEquiv i p hp (conformalCovariantDerivative φ hφ s p v) =
      localCovariantDerivative (hyperplaneLocalCoefficient i s) (lineChart i p)
        (mvfderiv projectiveRealModel (lineChart i) p v) +
      partialDifferential (scalarChart φ i) (lineChart i p)
        (mvfderiv projectiveRealModel (lineChart i) p v) * hyperplaneFiberEquiv i p hp (s p) := by
  rw [conformalCovariantDerivative_apply, map_add, map_smul,
    hyperplaneCovariantDerivative_local i s p hp hs v, partialAt_eq_chart φ hφ i p hp v]
  rfl

theorem conformalCovariantDerivative_complex_smul (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) (a : ℂ)
    (s : ∀ p, HyperplaneFiber p) (p : PLine)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p) :
    conformalCovariantDerivative φ hφ (a • s) p =
      a • conformalCovariantDerivative φ hφ s p := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [conformalCovariantDerivative_apply, _root_.smul_apply]
  rw [hyperplaneCovariantDerivative_complex_smul a s p hs]
  simp only [_root_.smul_apply, smul_add]
  congr 1
  exact smul_comm (partialAt φ hφ p v) a (s p)

end WP.Geometry.ConformalChern
