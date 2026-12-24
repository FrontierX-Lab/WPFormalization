import Papers.WP.Proof.Spectral.Huang.Nonsimple.PhysicalKernelMeasurability
import Papers.WP.Proof.Spectral.Huang.Nonsimple.FibreBasics

noncomputable section
universe u v w
namespace WP.V5.Spectral.RetainedProof
open WP WP.External MeasureTheory Finset

/-- Used only to prove measurability: on physical edges these are the original
slot lengths, and off physical edges the actual fibre is identically zero. -/
def clampedSlots {k:ℕ}(p:CarrierPattern k)(y:p.Edge→ℝ) : Fin k→ℝ :=
  fun i=>max 0 (p.slotLengths y i)

lemma clampedSlots_continuous {k:ℕ}(p:CarrierPattern k) : Continuous (clampedSlots p) := by
  apply continuous_pi
  intro i
  exact continuous_const.max ((continuous_apply i).comp p.slotLengths_continuous)

lemma clampedSlots_nonneg {k:ℕ}(p:CarrierPattern k)(y:p.Edge→ℝ) :
    ∀i,0 ≤ clampedSlots p y i := fun _=>le_max_left _ _

lemma clampedSlots_eq {k:ℕ}(p:CarrierPattern k)(y:p.Edge→ℝ)(hy:∀e,0<y e) :
    clampedSlots p y=p.slotLengths y := by
  funext i
  exact max_eq_right (p.slotLengths_positive y hy i).le

/-- Literal signed fibre products agree everywhere with products using the
nonnegative auxiliary extension. No value of a negative-boundary volume is used. -/
lemma fibre_weight_clamp {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (h a k:ℕ)(hs:Stable h (a+k))(p:CarrierPattern k)(f:ℝ→ℝ)(T:ℝ)(q:(Fin k→ℝ)→ℝ) :
    (fun y=>edgeFibre A h a k hs p f T y*q (p.slotLengths y))=
      (fun y=>edgeFibre A h a k hs p f T y*q (clampedSlots p y)) := by
  funext y
  by_cases hy:∀e,0<y e
  · rw [clampedSlots_eq p y hy]
  · rw [edge_fibre_zero_nonpositive A h a k hs p f T y hy,zero_mul,zero_mul]

lemma actual_fibre_weight_measurable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (h a k:ℕ)(hs:Stable h (a+k))(p:CarrierPattern k)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)
    (q:(Fin k→ℝ)→ℝ)(hq:Measurable (fun y=>q (clampedSlots p y))) :
    Measurable (fun y=>edgeFibre A h a k hs p f T y*q (p.slotLengths y)) := by
  rw [fibre_weight_clamp A h a k hs p f T q]
  exact (edge_fibre_measurable A h a k hs p f T B hf).mul hq

end WP.V5.Spectral.RetainedProof
