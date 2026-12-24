import Papers.WP.Proof.Local.AnnularFibreBounds.Bounds
import Papers.WP.Proof.Local.PositiveTupleExpansion.Vanishing
import Papers.WP.Proof.Local.CyclicTupleUnfolding.ParabolicSigned
import Papers.WP.Proof.Local.CarrierIntegrability.Area

/-! The original elementary ordered frame fibres. Each actual parabolic
cusp gives the standard period-one fibre with both generator signs. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

universe u v

namespace WP.V5.Stage1.CyclicModels

open WP.V5.Stage1.CyclicUnfold WP.V5.Stage1.PositiveTupleSplit
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.FixedTuple WP.V5.Local.BasedCarrier WP.V5.Local.CosetUnfolding
open WP.V5.Local.CarrierIntegrability WP.External.HyperbolicPacking
open WP.V5.Local.TupleIntegral WP.V5.Stage1.AnnularBound
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

/-- On the actual finite-area source, the complete parabolic part of the
original ordered signed statistic is the number of original cusps times
the exact standard period-one fibre. -/
theorem original_parabolic_rooted_fibre_total (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
    (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (P : PeripheralSystem (sourceGroup B.surface h) n)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : (Fin j → PSL2) → ℝ)
    (hf : Measurable f) (C : ℝ) (hC : ∀ a, |f a| ≤ C) :
    (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j (parabolicTupleSubset B h j)
        (parabolicTupleSubset_invariant B h j) f fr ∂frameMeasure (sourceGroup B.surface h)) =
      (n : ℝ) * parabolicSignedFibre R j f := by
  let : IsFiniteMeasure (frameMeasure (sourceGroup B.surface h)) := source_frame_finite B.surface hc h l
  rw [parabolic_signed_cyclic_cover_expansion B h P R hR j hj f hf C hC]
  change (∑ i : Fin n, cyclicSignedFrameFibre (sourceGroup B.surface h) (P.generator i) R j f) = _
  have hFibre (i : Fin n) :
      cyclicSignedFrameFibre (sourceGroup B.surface h) (P.generator i) R j f =
        parabolicSignedFibre R j f := by
    apply parabolic_cover_signedFibre _ _ (fun he => (P.primitive i).1 (Subtype.ext he)) _ R j f hf
    obtain ⟨A,hA,hpar⟩ := P.parabolic i
    exact ⟨A,hA,matrix_parabolic_abs_trace A hpar⟩
  simp_rw [hFibre]
  simp

/-- When the physical waist exceeds the radius, neither sign occurs in
any frame, so the entire positive-order fibre vanishes. -/
theorem hyperbolic_signed_fibre_zero_of_radius_lt (L : ℝ) (hL : 0 < L)
    (R : ℝ) (hR : R < L) (j : ℕ) (hj : 0 < j) (f : (Fin j → PSL2) → ℝ) :
    hyperbolicSignedFibre L hL R j f = 0 := by
  have hAbsent (z : ℍ) : ¬ dist z (projectSL (diagonal L) • z) ≤ R := by
    rw [hyperbolic_root_transverse_iff L hL R z]
    have hS : 0 < Real.sinh (L / 2) := Real.sinh_pos_iff.mpr (by linarith)
    have hB : Real.sinh (R / 2) / Real.sinh (L / 2) < 1 := by
      exact (div_lt_one hS).mpr (Real.sinh_lt_sinh.mpr (by linarith))
    exact not_le_of_gt (hB.trans_le (Real.one_le_cosh _))
  have hNN (g : (Fin j → PSL2) → ℝ≥0∞) (fr : FrameBundle (hyperbolicModel L hL)) :
      quotientTupleSum (hyperbolicModel L hL) R j univ
        (univ_tuple_invariant _ j) g fr = 0 := by
    induction fr using Quotient.inductionOn with
    | h x =>
      change tupleSum (hyperbolicModel L hL) R j univ g x = 0
      exact cyclic_tuple_sum_off_generator _ _ (hyperbolicModel_group L hL)
        R j hj g x (hAbsent _)
  have hPoint (fr : FrameBundle (hyperbolicModel L hL)) :
      signedQuotientTupleSum (hyperbolicModel L hL) R j univ
        (univ_tuple_invariant _ j) f fr = 0 := by
    unfold signedQuotientTupleSum
    simp only [hNN, ENNReal.toReal_zero, sub_self]
  unfold hyperbolicSignedFibre
  simp_rw [hPoint]
  exact integral_zero _ _

end WP.V5.Stage1.CyclicModels
