import Papers.WP.Proof.Analysis.Painleve.GIKM.HalfRayBoundaryCauchy

/-! Restriction and zero extension between nested real L² parameter sets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveCauchyActual

open MeasureTheory Filter Set
open scoped ENNReal

private abbrev lineMeasure (s : Set ℝ) : Measure ℝ := volume.restrict s

private lemma restrictNestedLine_memLp {s t : Set ℝ} (h : s ⊆ t) (f : RestrictedLineL2 t) :
    MemLp f 2 (lineMeasure s) :=
  (Lp.memLp f).mono_measure (Measure.restrict_mono h le_rfl)

private lemma extendNestedLine_memLp {s t : Set ℝ} (hs : MeasurableSet s) (h : s ⊆ t)
    (f : RestrictedLineL2 s) : MemLp (s.indicator f) 2 (lineMeasure t) := by
  apply (memLp_indicator_iff_restrict hs).mpr
  rw [Measure.restrict_restrict hs, inter_eq_left.mpr h]
  exact Lp.memLp f

/-- Restrict from a real parameter set to its subset. -/
def restrictNestedLine {s t : Set ℝ} (h : s ⊆ t) :
    RestrictedLineL2 t →L[ℂ] RestrictedLineL2 s := by
  let R : RestrictedLineL2 t → RestrictedLineL2 s := fun f => (restrictNestedLine_memLp h f).toLp _
  let m : lineMeasure s ≤ lineMeasure t := Measure.restrict_mono h le_rfl
  let Rlin : RestrictedLineL2 t →ₗ[ℂ] RestrictedLineL2 s :=
    { toFun := R
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(restrictNestedLine_memLp h (f + g)).coeFn_toLp,
          (restrictNestedLine_memLp h f).coeFn_toLp, (restrictNestedLine_memLp h g).coeFn_toLp,
          Lp.coeFn_add (R f) (R g), ae_mono m (Lp.coeFn_add f g)] with x hfg hf hg hab hc
        change R f x = f x at hf
        change R g x = g x at hg
        refine hfg.trans (hc.trans ?_)
        rw [hab]
        change f x + g x = R f x + R g x
        rw [hf, hg]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(restrictNestedLine_memLp h (c • f)).coeFn_toLp,
          (restrictNestedLine_memLp h f).coeFn_toLp, Lp.coeFn_smul c (R f),
          ae_mono m (Lp.coeFn_smul c f)] with x hcf hf hcd he
        change R f x = f x at hf
        change R (c • f) x = (c • R f : RestrictedLineL2 s) x
        refine hcf.trans (he.trans ?_)
        rw [hcd]
        change c • f x = c • R f x
        rw [hf] }
  exact Rlin.mkContinuous 1 fun f => by
    change ‖(restrictNestedLine_memLp h f).toLp _‖ ≤ 1 * ‖f‖
    rw [Lp.norm_toLp, one_mul, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ m)

theorem restrictNestedLine_ae {s t : Set ℝ} (h : s ⊆ t) (f : RestrictedLineL2 t) :
    (restrictNestedLine h f : ℝ → ℂ) =ᵐ[lineMeasure s] f :=
  (restrictNestedLine_memLp h f).coeFn_toLp

theorem norm_restrictNestedLine_le {s t : Set ℝ} (h : s ⊆ t) :
    ‖restrictNestedLine h‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  change ‖(restrictNestedLine_memLp h f).toLp _‖ ≤ _
  rw [Lp.norm_toLp, one_mul, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl))

/-- Extend by zero into a larger real parameter set. -/
def extendNestedLine {s t : Set ℝ} (hs : MeasurableSet s) (h : s ⊆ t) :
    RestrictedLineL2 s →L[ℂ] RestrictedLineL2 t := by
  let E : RestrictedLineL2 s → RestrictedLineL2 t := fun f => (extendNestedLine_memLp hs h f).toLp _
  let Elin : RestrictedLineL2 s →ₗ[ℂ] RestrictedLineL2 t :=
    { toFun := E
      map_add' := fun f g => by
        apply Lp.ext
        have hadd : ∀ᵐ x ∂lineMeasure t, x ∈ s → (f + g) x = f x + g x := by
          apply (ae_restrict_iff' hs).mp
          rw [Measure.restrict_restrict hs, inter_eq_left.mpr h]
          exact Lp.coeFn_add f g
        filter_upwards [(extendNestedLine_memLp hs h (f + g)).coeFn_toLp,
          (extendNestedLine_memLp hs h f).coeFn_toLp, (extendNestedLine_memLp hs h g).coeFn_toLp,
          Lp.coeFn_add (E f) (E g), hadd] with x hfg hf hg hab hc
        change E (f + g) x = _ at hfg
        change E f x = _ at hf
        change E g x = _ at hg
        rw [hfg, hab, Pi.add_apply, hf, hg]
        by_cases hx : x ∈ s
        · simp only [indicator_of_mem hx, hc hx]
        · simp only [indicator_of_notMem hx, add_zero]
      map_smul' := fun c f => by
        apply Lp.ext
        have hsmul : ∀ᵐ x ∂lineMeasure t, x ∈ s → (c • f) x = c • f x := by
          apply (ae_restrict_iff' hs).mp
          rw [Measure.restrict_restrict hs, inter_eq_left.mpr h]
          exact Lp.coeFn_smul c f
        filter_upwards [(extendNestedLine_memLp hs h (c • f)).coeFn_toLp,
          (extendNestedLine_memLp hs h f).coeFn_toLp, Lp.coeFn_smul c (E f), hsmul]
          with x hcf hf hcd he
        change E (c • f) x = _ at hcf
        change E f x = _ at hf
        change E (c • f) x = (c • E f : RestrictedLineL2 t) x
        rw [hcf, hcd, Pi.smul_apply, hf]
        by_cases hx : x ∈ s
        · simp only [indicator_of_mem hx, he hx]
        · simp only [indicator_of_notMem hx, smul_zero] }
  exact Elin.mkContinuous 1 fun f => by
    change ‖(extendNestedLine_memLp hs h f).toLp _‖ ≤ 1 * ‖f‖
    rw [Lp.norm_toLp, one_mul, eLpNorm_indicator_eq_eLpNorm_restrict hs,
      Measure.restrict_restrict hs, inter_eq_left.mpr h, Lp.norm_def]

theorem extendNestedLine_ae {s t : Set ℝ} (hs : MeasurableSet s) (h : s ⊆ t)
    (f : RestrictedLineL2 s) :
    (extendNestedLine hs h f : ℝ → ℂ) =ᵐ[lineMeasure t] s.indicator f :=
  (extendNestedLine_memLp hs h f).coeFn_toLp

theorem norm_extendNestedLine_le {s t : Set ℝ} (hs : MeasurableSet s) (h : s ⊆ t) :
    ‖extendNestedLine hs h‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  change ‖(extendNestedLine_memLp hs h f).toLp _‖ ≤ _
  rw [Lp.norm_toLp, one_mul, eLpNorm_indicator_eq_eLpNorm_restrict hs,
    Measure.restrict_restrict hs, inter_eq_left.mpr h, Lp.norm_def]

end WP.Analysis.PainleveCauchyActual
