import Papers.WP.Proof.Local.CyclicTupleUnfolding.ParabolicSum
import Papers.WP.Proof.Local.CyclicTupleUnfolding.SignedIntegral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Stage1.CyclicUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.RootClosed
open WP.V5.Local.FixedTuple WP.V5.Local.CosetUnfolding WP.V5.Local.CarrierIntegrability
open WP.V5.Stage1.PositiveTupleSplit
open WP.External.HyperbolicPacking

lemma quotientTupleSum_ofReal_ne_top (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (S : Set (PrimitiveDeckTuple Gamma j)) (hS : ConjugationInvariant Gamma j S)
    (f : (Fin j → PSL2) → ℝ) (fr : FrameBundle Gamma) :
    quotientTupleSum Gamma R j S hS (fun a => ENNReal.ofReal (f a)) fr≠⊤ := by
  induction fr using Quotient.inductionOn with
  | h x =>
    change tupleSum Gamma R j S (fun a => ENNReal.ofReal (f a)) x≠⊤
    rw [tupleSum_eq_finite]
    simp only [ENNReal.sum_ne_top]
    intro t _ht
    split_ifs <;> simp

variable (B : BorderedGeometry.{u,v}) (h : DeckRegularity B.surface)

theorem parabolic_signed_quotient_label_partition {n : ℕ}
    (P : PeripheralSystem (sourceGroup B.surface h) n) (R : ℝ) (j : ℕ) (hj : 0<j)
    (f : (Fin j → PSL2) → ℝ) (fr : FrameBundle (sourceGroup B.surface h)) :
    signedQuotientTupleSum (sourceGroup B.surface h) R j (parabolicTupleSubset B h j)
      (parabolicTupleSubset_invariant B h j) f fr =
      ∑ i : Fin n, signedQuotientTupleSum (sourceGroup B.surface h) R j
        (cyclicOrbitTupleSubset (sourceGroup B.surface h) (P.generator i) j)
        (cyclicOrbitTupleSubset_invariant _ _ j hj) f fr := by
  unfold signedQuotientTupleSum
  rw [parabolic_quotient_label_partition B h P R j hj (fun a => ENNReal.ofReal (f a)),
    parabolic_quotient_label_partition B h P R j hj (fun a => ENNReal.ofReal (-f a))]
  simp only [tsum_fintype]
  rw [ENNReal.toReal_sum (fun _i _hi => quotientTupleSum_ofReal_ne_top _ R j _ _ f fr),
    ENNReal.toReal_sum (fun _i _hi => quotientTupleSum_ofReal_ne_top _ R j _ _ (fun a => -f a) fr),
    ←Finset.sum_sub_distrib]

theorem parabolic_signed_cyclic_cover_expansion
    [IsFiniteMeasure (frameMeasure (sourceGroup B.surface h))] {n : ℕ}
    (P : PeripheralSystem (sourceGroup B.surface h) n)
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (f : (Fin j → PSL2) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a, |f a|≤C) :
    (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j (parabolicTupleSubset B h j)
      (parabolicTupleSubset_invariant B h j) f fr ∂frameMeasure (sourceGroup B.surface h))=
      ∑ i : Fin n, ∫ fr, signedQuotientTupleSum
        (subgroupSurface (sourceGroup B.surface h) (Subgroup.zpowers (P.generator i))) R j univ
        (univ_tuple_invariant _ j) f fr ∂frameMeasure
          (subgroupSurface (sourceGroup B.surface h) (Subgroup.zpowers (P.generator i))) := by
  have hI (i : Fin n) := (cyclic_orbit_signed_frame_integral (sourceGroup B.surface h) (P.generator i)
    (peripheral_native_primitive _ P i) R hR j hj f hf C hC).1
  calc
    _ = ∫ fr, ∑ i : Fin n, signedQuotientTupleSum (sourceGroup B.surface h) R j
        (cyclicOrbitTupleSubset (sourceGroup B.surface h) (P.generator i) j)
        (cyclicOrbitTupleSubset_invariant _ _ j hj) f fr ∂frameMeasure (sourceGroup B.surface h) :=
      integral_congr_ae (Filter.Eventually.of_forall (parabolic_signed_quotient_label_partition B h P R j hj f))
    _ = ∑ i : Fin n, ∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j
        (cyclicOrbitTupleSubset (sourceGroup B.surface h) (P.generator i) j)
        (cyclicOrbitTupleSubset_invariant _ _ j hj) f fr ∂frameMeasure (sourceGroup B.surface h) :=
      integral_finsetSum _ (fun i _hi => hI i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact (cyclic_orbit_signed_frame_integral (sourceGroup B.surface h) (P.generator i)
        (peripheral_native_primitive _ P i) R hR j hj f hf C hC).2.2

end WP.V5.Stage1.CyclicUnfold
