import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompactWeightGreenOperator
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MeasuredCompactBandOperator
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualReferenceEndOperators
import Mathlib.Topology.UrysohnsLemma

/-! The signed difference of the original Green operators has the
same literal kernel on every vector of the actual compact band. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace
open scoped NNReal UpperHalfPlane MatrixGroups ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

set_option maxHeartbeats 1900000 in
-- Reuse the exact original Green operator while localizing both arbitrary L² arguments.
/-- The actual original signed Green difference restricted to its
measured band acts by the original Green function in both variables. -/
theorem actual_compact_band_green_difference_readout {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : ℝ≥0) (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (c : ℂ)
    (P : ℝ → ℂ) (hP : P = Function.update (fun d : ℝ =>
      freeHyperbolicGreenProfile (r : ℂ) d - freeHyperbolicGreenProfile (w : ℂ) d) 0 c)
    (hK : Continuous (Function.uncurry (orbitRegularizedGreenDifferenceKernel (sourceGroup s) P)))
    (B : Set (OrbitSurface (sourceGroup s))) (hB : MeasurableSet B)
    (C : Set (OrbitSurface (sourceGroup s))) (hC : IsCompact C) (hBC : B ⊆ C)
    (q : X → OrbitSurface (sourceGroup s))
    (hQ : MeasurePreserving q μ ((OrbitSurface.area (sourceGroup s)).restrict B))
    (V : ActualPDE.L2Space (sourceGroup s) →L[ℂ] Lp ℂ 2 μ)
    (hV : ∀ f : ActualPDE.L2Space (sourceGroup s), V f =ᵐ[μ] f ∘ q)
    (hOff : ∀ f : Lp ℂ 2 μ, ∀ᵐ x ∂OrbitSurface.area (sourceGroup s), x ∉ B → V.adjoint f x = 0) :
    let R := literalSourceSphericalGreen s r hr - literalSourceSphericalGreen s w hw
    let K := orbitRegularizedGreenDifferenceKernel (sourceGroup s) P
    ∀ f : Lp ℂ 2 μ, V (R (V.adjoint f)) =ᵐ[μ]
      fun x => ∫ y, K (q x) (q y) * f y ∂μ := by
  dsimp only
  let Γ := sourceGroup s
  let ρ := OrbitSurface.area Γ
  let H := ActualPDE.L2Space Γ
  let R := literalSourceSphericalGreen s r hr - literalSourceSphericalGreen s w hw
  let K := orbitRegularizedGreenDifferenceKernel Γ P
  obtain ⟨ψ,hψC,_,hψK,hψBound⟩ := exists_continuous_one_zero_of_isCompact hC
    isClosed_empty (disjoint_empty C)
  have hψ₁ : ∀ x ∈ B, ψ x = 1 := fun x hx => hψC (hBC hx)
  obtain ⟨J,hJS,_,hJ⟩ := exists_actual_real_surface_multiplier Γ ψ ψ.continuous.measurable
    (fun x => by rw [abs_of_nonneg (hψBound x).1]; exact (hψBound x).2)
  have hJQ : ∀ᵐ x ∂μ, ψ (q x) = 1 :=
    (hQ.quasiMeasurePreserving.ae (ae_restrict_mem hB)).mono (fun x hx => hψ₁ (q x) hx)
  have hVJ (u : H) : V (J u) = V u := by
    apply Lp.ext
    have hqQ : Measure.QuasiMeasurePreserving q μ ρ :=
      hQ.quasiMeasurePreserving.mono_right Measure.restrict_le_self.absolutelyContinuous
    filter_upwards [hV (J u),hV u,hqQ.ae (hJ u),hJQ] with x hx hy hz hOne
    rw [hx,hy,Function.comp_apply,Function.comp_apply,hz,hOne,Complex.ofReal_one,one_mul]
  have hJV (f : Lp ℂ 2 μ) : J (V.adjoint f) = V.adjoint f := by
    apply Lp.ext
    filter_upwards [hJ (V.adjoint f),hOff f] with x hx hxOff
    rw [hx]
    by_cases h : x ∈ B
    · rw [hψ₁ x h,Complex.ofReal_one,one_mul]
    · rw [hxOff h,mul_zero]
  let A := J.comp (R.comp J)
  let F (x y : OrbitSurface Γ) : ℂ := (ψ x : ℂ) * K x y * (ψ y : ℂ)
  have hRow (x : OrbitSurface Γ) : MemLp (fun y => conj (F x y)) 2 ρ := by
    have hCont : Continuous (fun y => conj (F x y)) :=
      Complex.continuous_conj.comp
        (((hK.comp (continuous_const.prodMk continuous_id)).const_mul (ψ x : ℂ)).mul
          (Complex.continuous_ofReal.comp ψ.continuous))
    have hSupp : tsupport (fun y => conj (F x y)) ⊆ tsupport ψ := by
      apply closure_minimal _ (isClosed_tsupport ψ)
      intro y hy
      by_contra h
      exact hy (by simp only [F,image_eq_zero_of_notMem_tsupport h,Complex.ofReal_zero,mul_zero,map_zero])
    exact hCont.memLp_of_hasCompactSupport (hψK.of_isClosed_subset (isClosed_tsupport _) hSupp)
  have hA : ∀ f : H, A f =ᵐ[ρ] fun x => ∫ y, F x y * f y ∂ρ :=
    actual_compact_weight_green_operator s r w hr hw c P hP hK ψ ψ.continuous hψK J hJS hJ
  intro f
  have hRead := measured_compact_band_kernel_readout μ μ ρ q q B B hQ hQ V V hV hV A F hRow hA f
  change V (J (R (J (V.adjoint f)))) =ᵐ[μ] _ at hRead
  rw [hJV,hVJ] at hRead
  refine hRead.trans ?_
  filter_upwards [hJQ] with x hx
  apply integral_congr_ae
  filter_upwards [hJQ] with y hy
  simp only [F,K,Γ,hx,hy,Complex.ofReal_one,one_mul,mul_one]

end WP.V5.Spectral.SchulzeExact
