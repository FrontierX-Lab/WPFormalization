import Papers.WP.Proof.Local.CarrierIntegrability.Area
import Papers.WP.Proof.Local.FixedTuple.Bounds

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Local.CarrierIntegrability
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.TupleIntegral
open WP.V5.Local.FixedTuple WP.V5.Local.SupportEvent WP.V5.Local.CarrierPartition
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- A real uniform primitive-window cap dominates the ACTUAL nonannular
source-frame observable and its integral. It depends only on R, before the
source, order, original support geometry and bounded test vary. The area
factor is the original source's physical area, never a finite funnel-cover
assumption. This is not the stronger intrinsic-core/perimeter fiber bound. -/
theorem nonannular_source_integral_uniform_bound (R : ℝ) (hR : 0≤R) :
    ∃ M : ℕ, ∀ (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
      (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
      (_l : SL2Lift (sourceDeck B.surface)) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞)
      (C : ℝ≥0∞), (∀ a, f a≤C) →
      (∫⁻ fr, quotientTupleSum (sourceGroup B.surface h) R j
        (nonannularPrimitiveTupleSubset B hc h SP j)
        (nonannularPrimitiveTupleSubset_invariant B hc h SP j) f fr
          ∂frameMeasure (sourceGroup B.surface h))≤(M : ℝ≥0∞)^j*C*B.surface.area univ := by
  obtain ⟨M,hM⟩ := uniform_tupleSum_bound R hR
  refine ⟨M,?_⟩
  intro B hc h SP l j f C hf
  have hpt (fr : FrameBundle (sourceGroup B.surface h)) :
      quotientTupleSum (sourceGroup B.surface h) R j (nonannularPrimitiveTupleSubset B hc h SP j)
        (nonannularPrimitiveTupleSubset_invariant B hc h SP j) f fr≤(M : ℝ≥0∞)^j*C := by
    induction fr using Quotient.inductionOn with
    | h x => exact hM (sourceGroup B.surface h) j _ f C hf x
  calc
    _ ≤ ∫⁻ _fr, (M : ℝ≥0∞)^j*C ∂frameMeasure (sourceGroup B.surface h) := lintegral_mono hpt
    _ = _ := by rw [lintegral_const,source_frame_mass_eq B.surface hc h l]

/-- In particular the original absolute-value Borel test has a finite
nonannular spatial integral on every fixed finite-area actual source. -/
theorem nonannular_absolute_integral_lt_top (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) (R : ℝ) (hR : 0≤R) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ) (C : ℝ) (hf : ∀ a, |f a|≤C) :
    (∫⁻ fr, quotientTupleSum (sourceGroup B.surface h) R j
      (nonannularPrimitiveTupleSubset B hc h SP j)
      (nonannularPrimitiveTupleSubset_invariant B hc h SP j) (fun a => ENNReal.ofReal |f a|) fr
        ∂frameMeasure (sourceGroup B.surface h))<⊤ := by
  obtain ⟨M,hM⟩ := nonannular_source_integral_uniform_bound R hR
  apply lt_of_le_of_lt (hM B hc h SP l j _ (ENNReal.ofReal C) (fun a => ENNReal.ofReal_le_ofReal (hf a)))
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)
    (lt_top_iff_ne_top.mpr B.surface.finite_area)

end WP.V5.Local.CarrierIntegrability
