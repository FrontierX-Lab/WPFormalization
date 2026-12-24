import Papers.WP.Proof.Geometry.MarkedCotangentReal
import Papers.WP.Proof.Geometry.HyperplaneConnectionMetric

noncomputable section
namespace WP.Geometry.MarkedFubiniStudy
open ProjectiveNodal ProjectiveLineBundle FubiniStudy
open Bundle Set Topology
open scoped ContDiff Manifold

lemma markedPushSection_add (a : Fin 4) (s t : ∀ b, MarkedCotangent a b) :
    markedPushSection a (s+t) = markedPushSection a s + markedPushSection a t := by
  funext b
  exact map_add (markedRealFiberEquiv a b) (s b) (t b)

lemma markedPushSection_real_smul (a : Fin 4) (g : PLine → ℝ)
    (s : ∀ b, MarkedCotangent a b) :
    markedPushSection a (g • s) = g • markedPushSection a s := by
  funext b
  exact map_smul (markedRealFiberEquiv a b) (g b) (s b)

/-- The transported operator takes values in the original relative cotangent fibers. -/
def markedConnectionOperator (a : Fin 4) (s : ∀ b, MarkedCotangent a b) (b : PLine) :
    TangentSpace projectiveRealModel b →L[ℝ] MarkedCotangent a b :=
  (markedRealFiberEquiv a b).symm.toContinuousLinearMap ∘L
    hyperplaneCovariantDerivative (markedPushSection a s) b

lemma markedConnectionOperator_transport (a : Fin 4) (s : ∀ b, MarkedCotangent a b) (b : PLine)
    (v : TangentSpace projectiveRealModel b) :
    markedRealFiberEquiv a b (markedConnectionOperator a s b v) =
      hyperplaneCovariantDerivative (markedPushSection a s) b v :=
  (markedRealFiberEquiv a b).apply_symm_apply _

lemma markedConnectionOperator_isCovariantDerivative (a : Fin 4) :
    IsCovariantDerivativeOn (I:=projectiveRealModel) hyperplaneModel
      (markedConnectionOperator a) Set.univ where
  add {s t b} hs ht _ := by
    have hs' := markedPushSection_differentiable a s b hs
    have ht' := markedPushSection_differentiable a t b ht
    apply ContinuousLinearMap.ext
    intro v
    apply (markedRealFiberEquiv a b).injective
    simp only [_root_.add_apply]
    rw [(markedRealFiberEquiv a b).map_add _ _]
    simp only [markedConnectionOperator_transport]
    rw [markedPushSection_add,
      hyperplaneCovariantDerivative.isCovariantDerivativeOnUniv.add hs' ht']
    rfl
  leibniz {s g b} hs hg _ := by
    have hs' := markedPushSection_differentiable a s b hs
    apply ContinuousLinearMap.ext
    intro v
    apply (markedRealFiberEquiv a b).injective
    simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply]
    rw [(markedRealFiberEquiv a b).map_add _ _,
      (markedRealFiberEquiv a b).map_smul (g b) _,
      (markedRealFiberEquiv a b).map_smul (mvfderiv projectiveRealModel g b v) _]
    simp only [markedConnectionOperator_transport]
    rw [markedPushSection_real_smul,
      hyperplaneCovariantDerivative.isCovariantDerivativeOnUniv.leibniz hs' hg]
    rfl

/-- The Mathlib connection on the same marked cotangent bundle already constructed from dπ. -/
def markedCovariantDerivative (a : Fin 4) :
    CovariantDerivative projectiveRealModel hyperplaneModel (MarkedCotangent a) :=
  ⟨markedConnectionOperator a,markedConnectionOperator_isCovariantDerivative a⟩

lemma markedCovariantDerivative_transport (a : Fin 4) (s : ∀ b, MarkedCotangent a b) (b : PLine)
    (v : TangentSpace projectiveRealModel b) :
    markedRealFiberEquiv a b (markedCovariantDerivative a s b v) =
      hyperplaneCovariantDerivative (markedPushSection a s) b v :=
  markedConnectionOperator_transport a s b v

end WP.Geometry.MarkedFubiniStudy
