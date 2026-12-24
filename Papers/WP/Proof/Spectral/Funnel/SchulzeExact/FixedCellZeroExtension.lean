import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The pinched half-cell embeds isometrically into the full signed cell,
with literal zero on the discarded coordinate half. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter

namespace WP.V5.Spectral.SchulzeExact

/-- On the original period cell, zero extension is a linear isometry and
agrees almost everywhere with the ordinary characteristic cutoff. -/
theorem exists_fixed_cell_zero_extension {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (V : Set X) (hV : MeasurableSet V) :
    ∃ U : Lp ℂ 2 (μ.restrict V) →ₗᵢ[ℂ] Lp ℂ 2 μ,
      ∀ f : Lp ℂ 2 (μ.restrict V), U f =ᵐ[μ] V.indicator f := by
  let L := Lp ℂ 2 (μ.restrict V)
  let M := Lp ℂ 2 μ
  have h (f : L) : MemLp (V.indicator f) 2 μ :=
    (memLp_indicator_iff_restrict hV).mpr (Lp.memLp f)
  let F (f : L) : M := (h f).toLp _
  have hF (f : L) : F f =ᵐ[μ] V.indicator f := (h f).coeFn_toLp
  have hLift {f g : X → ℂ} (hEq : f =ᵐ[μ.restrict V] g) :
      V.indicator f =ᵐ[μ] V.indicator g := by
    rw [Filter.EventuallyEq,ae_restrict_iff' hV] at hEq
    filter_upwards [hEq] with x hx
    by_cases hX : x ∈ V
    · simpa only [indicator_of_mem hX] using hx hX
    · rw [indicator_of_notMem hX,indicator_of_notMem hX]
  refine ⟨{ toFun := F
            map_add' := ?_
            map_smul' := ?_
            norm_map' := ?_ },hF⟩
  · intro f g
    apply Lp.ext
    filter_upwards [hF (f+g),hF f,hF g,Lp.coeFn_add (F f) (F g),hLift (Lp.coeFn_add f g)]
      with x hfg hf hg hAdd hInd
    rw [hfg,hAdd,hInd]
    by_cases hx : x ∈ V <;> simp [hx,hf,hg,Pi.add_apply]
  · intro c f
    apply Lp.ext
    filter_upwards [hF (c • f),hF f,Lp.coeFn_smul c (F f),hLift (Lp.coeFn_smul c f)]
      with x hcf hf hSmul hInd
    simp only [RingHom.id_apply]
    rw [hcf,hSmul,hInd]
    by_cases hx : x ∈ V <;> simp [hx,hf,Pi.smul_apply]
  · intro f
    change ‖F f‖ = ‖f‖
    rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (hF f),eLpNorm_indicator_eq_eLpNorm_restrict hV]

end WP.V5.Spectral.SchulzeExact
