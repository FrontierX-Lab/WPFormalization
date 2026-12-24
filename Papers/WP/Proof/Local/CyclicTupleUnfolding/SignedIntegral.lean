import Papers.WP.Proof.Local.CyclicTupleUnfolding.Integral
import Papers.WP.Proof.Local.CarrierIntegrability.Parts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Stage1.CyclicUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.RootClosed WP.V5.Local.FixedTuple
open WP.V5.Local.CosetUnfolding WP.V5.Local.CarrierIntegrability

/-- Bounded actual window tests have finite absolute integral on any
finite-frame-mass ORIGINAL source. This is a genuine uniform-count estimate,
not an integrability hypothesis on the cyclic cover. -/
theorem finite_source_absolute_subset_integral (Gamma : SurfaceGroup)
    [IsFiniteMeasure (frameMeasure Gamma)] (R : ℝ) (hR : 0≤R) (j : ℕ)
    (S : Set (PrimitiveDeckTuple Gamma j)) (hS : ConjugationInvariant Gamma j S)
    (f : (Fin j → PSL2) → ℝ) (C : ℝ) (hC : ∀ a, |f a|≤C) :
    (∫⁻ fr, quotientTupleSum Gamma R j S hS (fun a => ENNReal.ofReal |f a|) fr ∂frameMeasure Gamma)≠⊤ := by
  obtain ⟨M,hM⟩ := uniform_tupleSum_bound R hR
  have hpt (fr : FrameBundle Gamma) :
      quotientTupleSum Gamma R j S hS (fun a => ENNReal.ofReal |f a|) fr ≤
        (M : ℝ≥0∞)^j*ENNReal.ofReal C := by
    induction fr using Quotient.inductionOn with
    | h x => exact hM Gamma j S _ _ (fun a => ENNReal.ofReal_le_ofReal (hC a)) x
  apply ne_top_of_le_ne_top _ (lintegral_mono hpt)
  rw [lintegral_const]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) (measure_ne_top _ _)

/-- Signed cyclic orbital integration on a finite-area ORIGINAL source.
Absolute integrability on the possibly infinite-area complete cyclic cover
is DERIVED from the proved nonnegative unfolding, not assumed. -/
theorem cyclic_orbit_signed_frame_integral (Gamma : SurfaceGroup)
    [IsFiniteMeasure (frameMeasure Gamma)] (c : Deck Gamma) (hc : NativePrimitive Gamma c)
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (f : (Fin j → PSL2) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a, |f a|≤C) :
    Integrable (signedQuotientTupleSum Gamma R j (cyclicOrbitTupleSubset Gamma c j)
      (cyclicOrbitTupleSubset_invariant Gamma c j hj) f) (frameMeasure Gamma) ∧
    Integrable (signedQuotientTupleSum (subgroupSurface Gamma (Subgroup.zpowers c)) R j univ
      (univ_tuple_invariant _ j) f) (frameMeasure (subgroupSurface Gamma (Subgroup.zpowers c))) ∧
    (∫ fr, signedQuotientTupleSum Gamma R j (cyclicOrbitTupleSubset Gamma c j)
      (cyclicOrbitTupleSubset_invariant Gamma c j hj) f fr ∂frameMeasure Gamma)=
      ∫ fr, signedQuotientTupleSum (subgroupSurface Gamma (Subgroup.zpowers c)) R j univ
        (univ_tuple_invariant _ j) f fr ∂frameMeasure (subgroupSurface Gamma (Subgroup.zpowers c)) := by
  have hA := finite_source_absolute_subset_integral Gamma R hR j (cyclicOrbitTupleSubset Gamma c j)
    (cyclicOrbitTupleSubset_invariant Gamma c j hj) f C hC
  have hD : (∫⁻ fr, quotientTupleSum (subgroupSurface Gamma (Subgroup.zpowers c)) R j univ
      (univ_tuple_invariant _ j) (fun a => ENNReal.ofReal |f a|) fr
        ∂frameMeasure (subgroupSurface Gamma (Subgroup.zpowers c)))≠⊤ := by
    rw [←cyclic_orbit_frame_integral Gamma c hc R j hj _ hf.abs.ennreal_ofReal]
    exact hA
  have hs := signed_integral_parts Gamma R j (cyclicOrbitTupleSubset Gamma c j)
    (cyclicOrbitTupleSubset_invariant Gamma c j hj) f hf (frameMeasure Gamma) hA
  have hd := signed_integral_parts (subgroupSurface Gamma (Subgroup.zpowers c)) R j univ
    (univ_tuple_invariant _ j) f hf _ hD
  refine ⟨hs.1,hd.1,?_⟩
  rw [hs.2,hd.2,
    cyclic_orbit_frame_integral Gamma c hc R j hj (fun a => ENNReal.ofReal (f a)) hf.ennreal_ofReal,
    cyclic_orbit_frame_integral Gamma c hc R j hj (fun a => ENNReal.ofReal (-f a)) hf.neg.ennreal_ofReal]

end WP.V5.Stage1.CyclicUnfold
