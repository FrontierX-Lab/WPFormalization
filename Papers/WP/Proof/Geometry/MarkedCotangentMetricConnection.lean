import Papers.WP.Proof.Geometry.MarkedCotangentConnection
import Papers.WP.Proof.Geometry.MarkedCotangentHermitian
import Papers.WP.Proof.Geometry.HyperplaneComplexConnection

noncomputable section
namespace WP.Geometry.MarkedFubiniStudy
open ProjectiveNodal ProjectiveLineBundle FubiniStudy
open Bundle Set Topology
open scoped ContDiff Manifold

def markedSectionPairing (a : Fin 4) (s t : ∀ b, MarkedCotangent a b) (b : PLine) : ℂ :=
  markedPairing a b (s b) (t b)

lemma markedSectionPairing_eq (a : Fin 4) (s t : ∀ b, MarkedCotangent a b) :
    markedSectionPairing a s t = hyperplaneSectionPairing (markedPushSection a s)
      (markedPushSection a t) := rfl

lemma markedSectionPairing_differentiable (a : Fin 4) (s t : ∀ b, MarkedCotangent a b) (b : PLine)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : MarkedCotangentTotal a)) b)
    (ht : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,t q⟩ : MarkedCotangentTotal a)) b) :
    MDifferentiableAt projectiveRealModel 𝓘(ℝ,ℂ) (markedSectionPairing a s t) b :=
  sectionPairing_differentiable _ _ b (markedPushSection_differentiable a s b hs)
    (markedPushSection_differentiable a t b ht)

/-- Metric compatibility for the genuine global marked connection and transported Hermitian
metric, tested on arbitrary manifold-differentiable sections. -/
lemma markedCovariantDerivative_metric (a : Fin 4) (s t : ∀ b, MarkedCotangent a b) (b : PLine)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : MarkedCotangentTotal a)) b)
    (ht : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,t q⟩ : MarkedCotangentTotal a)) b)
    (v : TangentSpace projectiveRealModel b) :
    mvfderiv projectiveRealModel (markedSectionPairing a s t) b v =
      markedPairing a b (markedCovariantDerivative a s b v) (t b) +
        markedPairing a b (s b) (markedCovariantDerivative a t b v) := by
  rw [markedSectionPairing_eq]
  rw [hyperplaneCovariantDerivative_metric _ _ b
    (markedPushSection_differentiable a s b hs) (markedPushSection_differentiable a t b ht)]
  simp only [markedPairing, ←markedRealFiberEquiv_apply, markedCovariantDerivative_transport]
  rfl

lemma markedPushSection_complex_smul (a : Fin 4) (c : ℂ) (s : ∀ b, MarkedCotangent a b) :
    markedPushSection a (c • s) = c • markedPushSection a s := by
  funext b
  exact map_smul (markedCotangentHyperplaneFiberEquiv a b) c (s b)

lemma markedCovariantDerivative_complex_smul (a : Fin 4) (c : ℂ)
    (s : ∀ b, MarkedCotangent a b) (b : PLine)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : MarkedCotangentTotal a)) b)
    (v : TangentSpace projectiveRealModel b) :
    markedCovariantDerivative a (c • s) b v = c • markedCovariantDerivative a s b v := by
  apply (markedCotangentHyperplaneFiberEquiv a b).injective
  rw [(markedCotangentHyperplaneFiberEquiv a b).map_smul c _]
  simp only [←markedRealFiberEquiv_apply, markedCovariantDerivative_transport]
  rw [markedPushSection_complex_smul]
  exact congrArg (fun L => L v) (hyperplaneCovariantDerivative_complex_smul c _ b
    (markedPushSection_differentiable a s b hs))

end WP.Geometry.MarkedFubiniStudy
