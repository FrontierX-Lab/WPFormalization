import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalEndCutoffAdjoint

/-! Composing the two literal measured cutoffs multiplies their real
end profiles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Stage1.IsometricTransplant WP.V5.Stage1.LocalTrialTransport

/-- A measured original cutoff reads any chosen L² representative on its
actual source, with the same raw profile. -/
theorem measured_region_cutoff_readout_of_memLp
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (B : Set X) (hB : MeasurableSet B) (e : X → Y)
    (he : Measure.QuasiMeasurePreserving e (μ.restrict B) ν)
    (χ : X → ℂ) (hOff : ∀ x ∉ B, χ x = 0) (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ)
    (hT : ∀ w : Lp ℂ 2 ν, T w =ᵐ[μ] fun x => χ x * w (e x))
    (u : Y → ℂ) (hu : MemLp u 2 ν) :
    T (hu.toLp u) =ᵐ[μ] fun x => χ x * u (e x) := by
  have hU := (ae_restrict_iff' hB).mp (he.ae hu.coeFn_toLp)
  filter_upwards [hT (hu.toLp u),hU] with x hx hEq
  rw [hx]
  by_cases hxB : x ∈ B
  · exact congrArg (fun z : ℂ => χ x * z) (hEq hxB)
  · rw [hOff x hxB,zero_mul,zero_mul]

/-- The product of the forward and adjoint cutoff reads exactly as the
product of the two literal bounded profiles on the original model. -/
theorem measured_end_cutoff_adjoint_composition
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [T2Space X] [T2Space Y]
    (μ : Measure X) (ν : Measure Y) (B : Set X) (C : Set Y) (hB : IsOpen B) (hC : IsOpen C)
    (E : B ≃ₜ C) (hMP : MeasurePreserving E (μ.comap Subtype.val) (ν.comap Subtype.val))
    (e : X → Y) (hE : ∀ x : B, (E x).val = e x.val)
    (he : Measure.QuasiMeasurePreserving e (μ.restrict B) ν)
    (χ κ : X → ℂ) (hκ : Measurable κ) (M : ℝ≥0) (hκBound : ∀ x ∈ B, ‖κ x‖ ≤ M)
    (hχOff : ∀ x ∉ B, χ x = 0) (hκOff : ∀ x ∉ B, κ x = 0)
    (T U : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ)
    (hT : ∀ u : Lp ℂ 2 ν, T u =ᵐ[μ] fun x => χ x * u (e x))
    (hU : ∀ u : Lp ℂ 2 ν, U u =ᵐ[μ] fun x => κ x * u (e x))
    (v : X → ℂ) (hv : MemLp v 2 μ) :
    T (U.adjoint (hv.toLp v)) =ᵐ[μ] fun x => χ x * (star (κ x) * v x) := by
  obtain ⟨hf,hF⟩ := measured_end_cutoff_adjoint_readout μ ν B C hB hC E hMP e hE
    κ hκ M hκBound hκOff U hU v hv
  let f := transport E (fun x : B => star (κ x.val) * v x.val)
  rw [hF]
  apply (measured_region_cutoff_readout_of_memLp μ ν B hB.measurableSet e he χ hχOff T hT f hf).trans
  apply ae_of_all
  intro x
  change χ x * f (e x) = χ x * (star (κ x) * v x)
  by_cases hx : x ∈ B
  · let a : B := ⟨x,hx⟩
    have hRead : f (E a).val = star (κ x) * v x := by
      change transport E (fun y : B => star (κ y.val) * v y.val) (E a).val = _
      rw [transport_on,E.symm_apply_apply]
    rw [hE a] at hRead
    exact congrArg (fun k => χ x * k) hRead
  · rw [hχOff x hx,zero_mul,zero_mul]

/-- The two literal cutoffs compose to the identity after the exterior
multiplier wherever their pointwise product is one. -/
theorem measured_nested_end_cutoff_glue
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [T2Space X] [T2Space Y]
    (μ : Measure X) (ν : Measure Y) (B : Set X) (C : Set Y) (hB : IsOpen B) (hC : IsOpen C)
    (E : B ≃ₜ C) (hMP : MeasurePreserving E (μ.comap Subtype.val) (ν.comap Subtype.val))
    (e : X → Y) (hE : ∀ x : B, (E x).val = e x.val)
    (he : Measure.QuasiMeasurePreserving e (μ.restrict B) ν)
    (χ κ θ : X → ℂ) (hκ : Measurable κ) (M : ℝ≥0) (hκBound : ∀ x ∈ B, ‖κ x‖ ≤ M)
    (hχOff : ∀ x ∉ B, χ x = 0) (hκOff : ∀ x ∉ B, κ x = 0)
    (T U : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ) (J : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : ∀ u : Lp ℂ 2 ν, T u =ᵐ[μ] fun x => χ x * u (e x))
    (hU : ∀ u : Lp ℂ 2 ν, U u =ᵐ[μ] fun x => κ x * u (e x))
    (hJ : ∀ u : Lp ℂ 2 μ, J u =ᵐ[μ] fun x => θ x * u x)
    (hOne : ∀ x, χ x * (star (κ x) * θ x) = θ x) (v : Lp ℂ 2 μ) :
    T (U.adjoint (J v)) = J v := by
  let w : Lp ℂ 2 μ := J v
  let hw := Lp.memLp w
  have h := measured_end_cutoff_adjoint_composition μ ν B C hB hC E hMP e hE he χ κ hκ
    M hκBound hχOff hκOff T U hT hU (w : X → ℂ) hw
  rw [Lp.toLp_coeFn] at h
  apply Lp.ext
  filter_upwards [h,hJ v] with x hx hθ
  calc
    _ = χ x * (star (κ x) * w x) := hx
    _ = χ x * (star (κ x) * (θ x * v x)) := congrArg (fun a => χ x * (star (κ x) * a)) hθ
    _ = θ x * v x := by rw [← mul_assoc (star (κ x)),← mul_assoc (χ x),hOne x]
    _ = _ := hθ.symm

end WP.V5.Spectral.SchulzeExact
