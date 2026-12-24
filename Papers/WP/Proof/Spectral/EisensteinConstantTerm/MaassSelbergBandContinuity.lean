import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MaassSelbergRadialForceModel
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The original finite cusp seam varies continuously in the spectral
parameter on the same compact positive height interval. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped ComplexConjugate Interval Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

/-- The literal physical seam integral of a two-column Maaß pair is
continuous whenever the moving scattering entry is continuous. -/
theorem maass_selberg_band_pair_continuousOn
    (a : ℂ) (b : ℂ→ℂ) (t : ℂ) {S : Set ℂ} (hB : ContinuousOn b S)
    {T : ℝ} (hT : 0<T) :
    let ξ (y : ℝ) := 1-Real.smoothTransition (y-T)
    ContinuousOn (fun s => ∫ y in T..T+1,
      ((ξ y)^2*(1/y^2):ℝ) •
        (conj (maassSelbergHeightWaves t a (b t) y)*maassSelbergHeightWaves s a (b s) y)) S := by
  intro ξ
  let K := Icc T (T+1)
  let ν := (volume : Measure ℝ).comap ((↑) : K→ℝ)
  let D (y : ℝ) := (ξ y)^2*(1/y^2)
  let F (s : ℂ) (y : ℝ) := D y •
    (conj (maassSelbergHeightWaves t a (b t) y)*maassSelbergHeightWaves s a (b s) y)
  let G (s : ℂ) (y : K) := F s y.val
  letI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  have hFν : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    have hm := (measurePreserving_subtype_coe (μa:=(volume : Measure ℝ)) (s:=K) measurableSet_Icc).map_eq
    have he := congrArg (fun m : Measure ℝ => m univ) hm
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ] at he
    rw [show ν univ=volume K from he]
    exact isCompact_Icc.measure_lt_top
  letI := hFν
  have hy (y : K) : 0<y.val := hT.trans_le y.property.1
  have hL : Continuous (fun y : K => (Real.log y.val:ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr
      fun y => (Real.continuousAt_log (hy y).ne').comp continuous_subtype_val.continuousAt)
  have hξ : Continuous ξ := continuous_const.sub
    (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const))
  have hD : Continuous (D ∘ ((↑) : K→ℝ)) := by
    change Continuous (fun y : K => (ξ y.val)^2*(1/y.val^2))
    exact ((hξ.comp continuous_subtype_val).pow 2).mul
      (continuous_const.div (continuous_subtype_val.pow 2) (fun y => pow_ne_zero _ (hy y).ne'))
  have hSet : MapsTo (Prod.fst : ℂ×K→ℂ) (S×ˢ univ) S := fun _ h => h.1
  have hB' : ContinuousOn (fun p : ℂ×K => b p.1) (S×ˢ univ) :=
    hB.comp continuous_fst.continuousOn hSet
  have hL' : Continuous (fun p : ℂ×K => (Real.log p.2.val:ℂ)) := hL.comp continuous_snd
  have hM : ContinuousOn (fun p : ℂ×K => maassSelbergHeightWaves p.1 a (b p.1) p.2.val)
      (S×ˢ univ) := by
    unfold maassSelbergHeightWaves complexLogHeightWave
    exact (continuous_const.mul (Complex.continuous_exp.comp (continuous_fst.mul hL'))).continuousOn.add
      (hB'.mul (Complex.continuous_exp.comp
        ((continuous_const.sub continuous_fst).mul hL')).continuousOn)
  have hN : Continuous (fun p : ℂ×K => conj (maassSelbergHeightWaves t a (b t) p.2.val)) := by
    unfold maassSelbergHeightWaves complexLogHeightWave
    exact Complex.continuous_conj.comp
      ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul hL'))).add
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul hL'))))
  have hG : ContinuousOn (Function.uncurry G) (S×ˢ univ) :=
    (hD.comp continuous_snd).continuousOn.smul (hN.continuousOn.mul hM)
  have hGI : ContinuousOn (fun s => ∫ y,G s y ∂ν) S :=
    continuousOn_integral_of_compact_support (k:=univ) isCompact_univ hG
      (fun _ y _ h => False.elim (h (mem_univ y)))
  have hSame (s : ℂ) : (∫ y,G s y ∂ν)=∫ y in T..T+1,F s y := by
    rw [show (∫ y,G s y ∂ν)=(∫ y : K,F s y.val ∂ν) from rfl,
      integral_subtype_comap measurableSet_Icc,intervalIntegral.integral_of_le (by linarith),
      integral_Icc_eq_integral_Ioc]
  simpa only [hSame,F,D] using hGI

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
