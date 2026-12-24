import Papers.WP.Proof.Spectral.MultiplierProperties.Imaginary
import Mathlib

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ActualMovingTests
open Set Filter MeasureTheory
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.MultiplierExistence
  WP.V5.Spectral.MultiplierProperties

/-- The literal source F(t)=f(i sqrt t), with the same original b and
its actual real cosh integral. No independently selected coordinate. -/
def coordinate (b : HuangMultiplier) (t : ℝ) : ℝ := b.imaginaryValue (Real.sqrt t)

lemma coordinate_integral (b : HuangMultiplier) (t : ℝ) :
    coordinate b t = ∫ u, b.h u * Real.cosh (Real.sqrt t * u) := rfl

lemma coordinate_fourier (b : HuangMultiplier) (t : ℝ) :
    b.f (Complex.I * (Real.sqrt t : ℂ)) = (coordinate b t : ℂ) :=
  imaginary_axis b _

lemma coordinate_zero (b : HuangMultiplier) : coordinate b 0 = 1 := by
  simp only [coordinate,Real.sqrt_zero,imaginaryValue_zero]

lemma coordinate_quarter (b : HuangMultiplier) : coordinate b (1/4) = b.endpoint := by
  rw [coordinate,show Real.sqrt (1/4:ℝ)=1/2 by norm_num]
  rfl

lemma coordinate_strictMonoOn (b : HuangMultiplier) : StrictMonoOn (coordinate b) (Ici 0) := by
  intro s hs t ht hst
  exact imaginaryValue_lt b (Real.sqrt_nonneg s) (Real.sqrt_lt_sqrt hs hst)

lemma coordinate_continuous (b : HuangMultiplier) : Continuous (coordinate b) := by
  rw [←continuousOn_univ]
  apply continuousOn_integral_of_compact_support (k := Icc (-b.L) b.L) isCompact_Icc
  · have hf : Continuous (fun p : ℝ × ℝ =>
        b.h p.2 * Real.cosh (Real.sqrt p.1 * p.2)) :=
      ((continuous_h b).comp continuous_snd).mul
        (Real.continuous_cosh.comp ((Real.continuous_sqrt.comp continuous_fst).mul continuous_snd))
    exact hf.continuousOn
  · intro t u ht hu
    have hh : b.h u = 0 := by
      by_contra h
      exact hu (b.support_h h)
    simp only [hh,zero_mul]

lemma coordinate_mapsTo (b : HuangMultiplier) :
    MapsTo (coordinate b) (Icc 0 (1/4)) (Icc 1 b.endpoint) := by
  intro t ht
  have hm := (coordinate_strictMonoOn b).monotoneOn
  have h0 : (0:ℝ) ∈ Ici (0:ℝ) := by norm_num
  constructor
  · simpa only [coordinate_zero] using hm h0 ht.1 ht.1
  · simpa only [coordinate_quarter] using hm ht.1 (show (1/4:ℝ)∈Ici 0 by norm_num) ht.2

lemma coordinate_surjOn (b : HuangMultiplier) :
    SurjOn (coordinate b) (Icc 0 (1/4)) (Icc 1 b.endpoint) := by
  have h := (coordinate_continuous b).continuousOn.surjOn_Icc
    (s := Icc (0:ℝ) (1/4)) (a := 0) (b := 1/4)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
  simpa only [coordinate_zero,coordinate_quarter] using h

/-- The actual source inverse on [1,a0], defined from the SAME coordinate
and its spectral domain. Its arbitrary totalization outside this range is
never claimed to be the source smooth extension. -/
def inverseCoordinate (b : HuangMultiplier) : ℝ → ℝ :=
  Function.invFunOn (coordinate b) (Icc 0 (1/4))

lemma inverseCoordinate_coordinate (b : HuangMultiplier) {t : ℝ} (ht : t ∈ Icc 0 (1/4)) :
    inverseCoordinate b (coordinate b t) = t := by
  exact ((coordinate_strictMonoOn b).injOn.mono (fun _ h => h.1)).leftInvOn_invFunOn ht

lemma inverseCoordinate_mem (b : HuangMultiplier) {x : ℝ} (hx : x ∈ Icc 1 b.endpoint) :
    inverseCoordinate b x ∈ Icc 0 (1/4) :=
  (coordinate_surjOn b).mapsTo_invFunOn hx

lemma coordinate_inverseCoordinate (b : HuangMultiplier) {x : ℝ} (hx : x ∈ Icc 1 b.endpoint) :
    coordinate b (inverseCoordinate b x) = x :=
  (coordinate_surjOn b).rightInvOn_invFunOn hx

lemma inverseCoordinate_one (b : HuangMultiplier) : inverseCoordinate b 1 = 0 := by
  simpa only [coordinate_zero] using inverseCoordinate_coordinate b (t := 0) (by constructor <;> norm_num)

lemma inverseCoordinate_endpoint (b : HuangMultiplier) : inverseCoordinate b b.endpoint = 1/4 := by
  simpa only [coordinate_quarter] using inverseCoordinate_coordinate b (t := 1/4) (by constructor <;> norm_num)

lemma coordinate_gt_one (b : HuangMultiplier) {t : ℝ} (ht : 0 < t) : 1 < coordinate b t := by
  have h0 : (0:ℝ) ∈ Ici (0:ℝ) := by norm_num
  simpa only [coordinate_zero] using coordinate_strictMonoOn b h0 ht.le ht

#print axioms coordinate
#print axioms coordinate_integral
#print axioms coordinate_fourier
#print axioms coordinate_zero
#print axioms coordinate_quarter
#print axioms coordinate_strictMonoOn
#print axioms coordinate_continuous
#print axioms coordinate_mapsTo
#print axioms coordinate_surjOn
#print axioms inverseCoordinate
#print axioms inverseCoordinate_coordinate
#print axioms inverseCoordinate_mem
#print axioms coordinate_inverseCoordinate
#print axioms inverseCoordinate_one
#print axioms inverseCoordinate_endpoint
#print axioms coordinate_gt_one
end WP.V5.Spectral.ActualMovingTests
