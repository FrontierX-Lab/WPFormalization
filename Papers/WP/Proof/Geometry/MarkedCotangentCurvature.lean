import Papers.WP.Proof.Geometry.MarkedCotangentMetricConnection
import Papers.WP.Proof.Geometry.HyperplaneConnectionCurvature

noncomputable section
namespace WP.Geometry.MarkedFubiniStudy
open ProjectiveNodal ProjectiveLineBundle FubiniStudy
open Bundle Set Topology
open scoped ContDiff Manifold

/-- Curvature endomorphisms obtained by conjugating the actual O(1) curvature with the
proved fiber identification. -/
def markedCurvatureAction (a : Fin 4) (b : PLine)
    (v w : TangentSpace projectiveRealModel b) (α : MarkedCotangent a b) : MarkedCotangent a b :=
  (markedCotangentHyperplaneFiberEquiv a b).symm
    (hyperplaneGlobalCurvature b ![v,w] • markedCotangentHyperplaneFiberEquiv a b α)

lemma markedCurvatureAction_scalar (a : Fin 4) (b : PLine)
    (v w : TangentSpace projectiveRealModel b) (α : MarkedCotangent a b) :
    markedCurvatureAction a b v w α = hyperplaneGlobalCurvature b ![v,w] • α := by
  rw [markedCurvatureAction,(markedCotangentHyperplaneFiberEquiv a b).symm.map_smul,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The same O(1) chart now serves as a genuine analytic frame of the marked line. -/
def markedFSChartCoordinate (a : Fin 4) (i : Bool) (b : PLine)
    (hb : b ∈ (lineChart i).source) : MarkedCotangent a b ≃L[ℂ] ℂ :=
  (markedCotangentHyperplaneFiberEquiv a b).trans (hyperplaneFiberEquiv i b hb)

lemma markedFSChartCoordinate_norm (a : Fin 4) (i : Bool) (b : PLine)
    (hb : b ∈ (lineChart i).source) (α : MarkedCotangent a b) :
    markedNormSq a b α = frameNormSq (lineChart i b) (markedFSChartCoordinate a i b hb α) :=
  hyperplaneNormSq_eq_chart i b hb _

lemma markedFS_unit_frame_norm (a : Fin 4) (i : Bool) (z : ℂ) :
    markedNormSq a (pointPatch i z)
      ((markedFSChartCoordinate a i _ (pointPatch_mem_lineChart i z)).symm 1) = frameWeight z := by
  rw [markedFSChartCoordinate_norm a i _ (pointPatch_mem_lineChart i z),
    ContinuousLinearEquiv.apply_symm_apply,lineChart_pointPatch,frameNormSq]
  simp

def markedFSLocalCoefficient (a : Fin 4) (i : Bool) (s : ∀ b, MarkedCotangent a b) : ℂ → ℂ :=
  hyperplaneLocalCoefficient i (markedPushSection a s)

lemma markedCovariantDerivative_local (a : Fin 4) (i : Bool)
    (s : ∀ b, MarkedCotangent a b) (b : PLine) (hb : b ∈ (lineChart i).source)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : MarkedCotangentTotal a)) b)
    (v : TangentSpace projectiveRealModel b) :
    markedFSChartCoordinate a i b hb (markedCovariantDerivative a s b v) =
      localCovariantDerivative (markedFSLocalCoefficient a i s) (lineChart i b)
        (mvfderiv projectiveRealModel (lineChart i) b v) := by
  change hyperplaneFiberEquiv i b hb (markedRealFiberEquiv a b
    (markedCovariantDerivative a s b v)) = _
  rw [markedCovariantDerivative_transport]
  exact hyperplaneCovariantDerivative_local i _ b hb
    (markedPushSection_differentiable a s b hs) v

/-- The curvature action is the commutator of the local operators that the preceding theorem
identifies with the actual global marked connection. This holds for arbitrary C² coefficients. -/
lemma markedCurvatureAction_commutator (a : Fin 4) (i : Bool)
    (s : ∀ b, MarkedCotangent a b) (b : PLine) (hb : b ∈ (lineChart i).source)
    (hs : ContDiff ℝ 2 (markedFSLocalCoefficient a i s))
    (v w : TangentSpace projectiveRealModel b) :
    markedFSChartCoordinate a i b hb (markedCurvatureAction a b v w (s b)) =
      localCovariantDerivative
        (fun z => localCovariantDerivative (markedFSLocalCoefficient a i s) z
          (mvfderiv projectiveRealModel (lineChart i) b w)) (lineChart i b)
          (mvfderiv projectiveRealModel (lineChart i) b v) -
      localCovariantDerivative
        (fun z => localCovariantDerivative (markedFSLocalCoefficient a i s) z
          (mvfderiv projectiveRealModel (lineChart i) b v)) (lineChart i b)
          (mvfderiv projectiveRealModel (lineChart i) b w) := by
  rw [markedCurvatureAction_scalar]
  change hyperplaneFiberEquiv i b hb
    (markedCotangentHyperplaneFiberEquiv a b (hyperplaneGlobalCurvature b ![v,w] • s b)) = _
  rw [(markedCotangentHyperplaneFiberEquiv a b).map_smul (hyperplaneGlobalCurvature b ![v,w]) _]
  exact hyperplaneGlobalCurvature_commutator i (markedPushSection a s) b hb hs v w

/-- The actual marked local curvature coefficient, obtained by applying its curvature
endomorphism to the unit frame. Both tangent vectors are pushed by the actual patch derivative. -/
def markedCurvatureCoefficient (a : Fin 4) (i : Bool) (z : ℂ) : ℂ :=
  let b := pointPatch i z
  let h := pointPatch_mem_lineChart i z
  let e := markedFSChartCoordinate a i b h
  e (markedCurvatureAction a b
    (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z (1 : ℂ))
    (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z Complex.I) (e.symm 1))

lemma markedCurvatureCoefficient_eq (a : Fin 4) (i : Bool) (z : ℂ) :
    markedCurvatureCoefficient a i z = curvaturePatchPullback i z ![1,Complex.I] := by
  simp only [markedCurvatureCoefficient,markedCurvatureAction_scalar]
  rw [(markedFSChartCoordinate a i (pointPatch i z)
    (pointPatch_mem_lineChart i z)).map_smul,
    ContinuousLinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]
  change hyperplaneGlobalCurvature (pointPatch i z)
    ![mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z (1 : ℂ),
      mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z Complex.I] =
    hyperplaneGlobalCurvature (pointPatch i z)
      (fun k => mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z (![1,Complex.I] k))
  congr 1
  funext k
  fin_cases k <;> rfl

lemma markedCurvatureCoefficient_normalized (a : Fin 4) (i : Bool) (z : ℂ) :
    Complex.I/(2*Real.pi)*markedCurvatureCoefficient a i z = (fsDensity z : ℂ) := by
  rw [markedCurvatureCoefficient_eq]
  exact globalCurvature_patch_normalized i z

/-- A concrete normalized curvature integral on either actual projective chart. Identification
with a global Chern class or a ψ intersection pairing is a separate remaining obligation. -/
lemma markedCurvatureCoefficient_integral (a : Fin 4) (i : Bool) :
    (∫ z : ℂ, (Complex.I/(2*Real.pi)*markedCurvatureCoefficient a i z).re) = 1 := by
  simp_rw [markedCurvatureCoefficient_eq]
  exact globalCurvature_patch_integral i

end WP.Geometry.MarkedFubiniStudy
