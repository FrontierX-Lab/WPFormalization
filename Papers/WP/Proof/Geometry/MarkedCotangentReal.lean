import Papers.WP.Proof.Geometry.ComplexManifoldReal
import Papers.WP.Proof.Geometry.FourPointCotangentHyperplane
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

noncomputable section
namespace WP.Geometry.MarkedFubiniStudy
open ProjectiveNodal ProjectiveLineBundle
open Bundle Set Topology
open scoped ContDiff Manifold

/-- Restriction of the actual complex fiber identification, preserving its continuous maps. -/
def markedRealFiberEquiv (a : Fin 4) (b : PLine) :
    MarkedCotangent a b ≃L[ℝ] HyperplaneFiber b where
  toLinearEquiv := (markedCotangentHyperplaneFiberEquiv a b).toLinearEquiv.restrictScalars ℝ
  continuous_toFun := (markedCotangentHyperplaneFiberEquiv a b).continuous
  continuous_invFun := (markedCotangentHyperplaneFiberEquiv a b).symm.continuous

instance hyperplane_continuousRealSMul (b : PLine) : ContinuousSMul ℝ (HyperplaneFiber b) := by
  refine ⟨?_⟩
  exact (Complex.continuous_ofReal.comp
    (continuous_fst : Continuous (Prod.fst : ℝ × HyperplaneFiber b → ℝ))).smul continuous_snd

instance markedCotangent_continuousRealSMul (a : Fin 4) (b : PLine) :
    ContinuousSMul ℝ (MarkedCotangent a b) := by
  refine ⟨?_⟩
  have h : Continuous (fun p : ℝ × MarkedCotangent a b => (p.1 : ℂ) • p.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd
  exact h

lemma markedRealFiberEquiv_apply (a : Fin 4) (b : PLine) (v : MarkedCotangent a b) :
    markedRealFiberEquiv a b v = markedCotangentHyperplaneFiberEquiv a b v := rfl

lemma markedRealFiberEquiv_symm_apply (a : Fin 4) (b : PLine) (v : HyperplaneFiber b) :
    (markedRealFiberEquiv a b).symm v = (markedCotangentHyperplaneFiberEquiv a b).symm v := rfl

lemma markedCotangentHyperplane_real_analytic (a : Fin 4) :
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ω
      (markedCotangentHyperplaneHomeomorph a) := by
  have h := markedCotangentHyperplaneHomeomorph_analytic a
  exact contMDiff_complex_prod_to_real h

lemma markedCotangentHyperplane_symm_real_analytic (a : Fin 4) :
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ω
      (markedCotangentHyperplaneHomeomorph a).symm := by
  have h := markedCotangentHyperplaneHomeomorph_symm_analytic a
  exact contMDiff_complex_prod_to_real h

def markedPushSection (a : Fin 4) (s : ∀ b, MarkedCotangent a b) (b : PLine) : HyperplaneFiber b :=
  markedRealFiberEquiv a b (s b)

lemma markedPushSection_differentiable (a : Fin 4) (s : ∀ b, MarkedCotangent a b) (b : PLine)
    (hs : MDifferentiableAt 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ))
      (fun q => (⟨q,s q⟩ : MarkedCotangentTotal a)) b) :
    MDifferentiableAt 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ))
      (fun q => (⟨q,markedPushSection a s q⟩ : HyperplaneTotal)) b := by
  have h := ((markedCotangentHyperplane_real_analytic a).mdifferentiableAt (by simp)).comp b hs
  have he : (markedCotangentHyperplaneHomeomorph a) ∘
      (fun q => (⟨q,s q⟩ : MarkedCotangentTotal a)) =
      (fun q => (⟨q,markedPushSection a s q⟩ : HyperplaneTotal)) := by
    funext q
    exact markedCotangentHyperplaneHomeomorph_fiber a q (s q)
  rw [he] at h
  exact h

end WP.Geometry.MarkedFubiniStudy
