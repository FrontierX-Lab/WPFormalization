import Papers.WP.Proof.Local.UniversalCyclicModels.ModelFibres
import Papers.WP.Proof.Local.TupleAnnular.CyclicConfiguration

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical
namespace WP.V5.Stage1.CyclicModels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.TupleAnnular
open WP.V5.Local.FixedTuple WP.V5.Local.Factorial.InversionProof WP.V5.Local.CarrierIntegrability
open WP.V5.Stage1.CyclicUnfold

lemma cyclic_univ_quotient_sum_eq_zero (Gamma : SurfaceGroup) (c : PSL2)
    (hGamma : Gamma.val.group=Subgroup.zpowers c) (R : ℝ) (j : ℕ) (hj : 2<j)
    (f : (Fin j→PSL2)→ℝ≥0∞) (fr : FrameBundle Gamma) :
    quotientTupleSum Gamma R j univ (univ_tuple_invariant _ j) f fr=0 := by
  induction fr using Quotient.inductionOn with
  | h x =>
    change tupleSum Gamma R j univ f x=0
    rw [tupleSum_eq_finite]
    have hc : (framedConfiguration Gamma R x).atoms.card≤2 :=
      primitiveConfiguration_cyclic_cap (reframedSurface Gamma x) R (x⁻¹*c*x)
        (reframe_cyclic Gamma c hGamma x)
    have : IsEmpty (OrderedTuple (framedConfiguration Gamma R x).atoms j) := ⟨by
      intro t
      have hh : j≤(framedConfiguration Gamma R x).atoms.card := by
        simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective t.val t.property
      exact (not_le_of_gt hj) (hh.trans hc)⟩
    simp

lemma cyclic_univ_signed_sum_eq_zero (Gamma : SurfaceGroup) (c : PSL2)
    (hGamma : Gamma.val.group=Subgroup.zpowers c) (R : ℝ) (j : ℕ) (hj : 2<j)
    (f : (Fin j→PSL2)→ℝ) (fr : FrameBundle Gamma) :
    signedQuotientTupleSum Gamma R j univ (univ_tuple_invariant _ j) f fr=0 := by
  unfold signedQuotientTupleSum
  rw [cyclic_univ_quotient_sum_eq_zero Gamma c hGamma R j hj,
    cyclic_univ_quotient_sum_eq_zero Gamma c hGamma R j hj]
  simp

/-- The literal universal parabolic and hyperbolic tuple fibres vanish
above order2. No measurability, boundedness, finite coarea or radius restriction
is needed. Primitive inverse signs have already been retained internally. -/
theorem universal_fibres_vanish (L : ℝ) (hL : 0<L) (R : ℝ) (j : ℕ) (hj : 2<j)
    (f : (Fin j→PSL2)→ℝ) :
    parabolicSignedFibre R j f=0 ∧ hyperbolicSignedFibre L hL R j f=0 := by
  constructor
  · unfold parabolicSignedFibre
    simp_rw [cyclic_univ_signed_sum_eq_zero parabolicModel _ parabolicModel_group R j hj]
    exact integral_zero _ _
  · unfold hyperbolicSignedFibre
    simp_rw [cyclic_univ_signed_sum_eq_zero (hyperbolicModel L hL) _ (hyperbolicModel_group L hL) R j hj]
    exact integral_zero _ _

theorem universal_NN_fibres_vanish (L : ℝ) (hL : 0<L) (R : ℝ) (j : ℕ) (hj : 2<j)
    (f : (Fin j→PSL2)→ℝ≥0∞) :
    parabolicNNFibre R j f=0 ∧ hyperbolicNNFibre L hL R j f=0 := by
  constructor
  · unfold parabolicNNFibre
    simp_rw [cyclic_univ_quotient_sum_eq_zero parabolicModel _ parabolicModel_group R j hj]
    exact lintegral_zero
  · unfold hyperbolicNNFibre
    simp_rw [cyclic_univ_quotient_sum_eq_zero (hyperbolicModel L hL) _ (hyperbolicModel_group L hL) R j hj]
    exact lintegral_zero

end WP.V5.Stage1.CyclicModels
