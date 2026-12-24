module

public import Papers.WP.Proof.Analysis.CauchyJump.ComplexResolventFamily
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open Set Filter TopologicalSpace
open scoped ContDiff Distributions Topology

namespace WP.V5.Task2.CriticalMoving.CauchyJump

private theorem cutoff_contains_distribution_support {T : SupportDistribution} {v : ℂ}
    (cut : ResolventCutoff T v) : distributionSupport T ⊆ tsupport cut.test := by
  intro x hx
  apply subset_tsupport
  change cut.test x ≠ 0
  rw [cut.equal_one x (cut.contains_support hx)]
  exact one_ne_zero

/-- Localizing the resolvent and taking its normalized difference leaves a
continuous family of smooth tests of the original fixed compact support. -/
theorem cauchyTransform_differentiableOn (T : SupportDistribution)
    (hT : IsCompact (distributionSupport T)) :
    DifferentiableOn ℂ (cauchyTransform T hT) (resolventDomain T) := by
  intro v hv
  obtain ⟨χ⟩ := resolventCutoff_nonempty T hT hv
  let K := cutoffCompact χ.test
  let W := (Complex.ofReal '' (K : Set ℝ))ᶜ
  have hW : IsOpen W := (K.isCompact.image Complex.continuous_ofReal).isClosed.isOpen_compl
  have hvW : v ∈ W := by
    rintro ⟨x, hx, rfl⟩
    exact χ.misses_pole x hx rfl
  obtain ⟨R, hR, hRW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hvW)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrW : Metric.closedBall v r ⊆ W := fun z hz ↦
    hRW (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hR)))
  let β : ContDiffBump v := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hPole : ∀ z ∈ tsupport (fun z ↦ β z), ∀ x ∈ tsupport χ.test, z ≠ (x : ℂ) := by
    intro z hz x hx hzx
    have hC : z ∈ Metric.closedBall v r := β.tsupport_eq ▸ hz
    exact hrW hC ⟨x, hx, hzx.symm⟩
  let slopeFamily := smoothResolventSlope χ.test β v
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) slopeFamily :=
    contDiff_smoothResolventSlope χ.test β v β.contDiff χ.misses_pole hPole
  let S (z : ℂ) : 𝓓_{K}(ℝ, ℂ) :=
    ⟨fun x ↦ slopeFamily (z, x), hSmooth.comp (contDiff_const.prodMk contDiff_id),
      fun x hx ↦ image_eq_zero_of_notMem_tsupport (f := fun y : ℝ ↦ slopeFamily (z, y))
        (fun he ↦ hx (tsupport_smoothResolventSlope χ.test β v z he))⟩
  have hS : Continuous S :=
    continuous_supported_smooth_family slopeFamily hSmooth K
      (tsupport_smoothResolventSlope χ.test β v)
  let L := supportedComplexPairing T K
  have hLim : Tendsto (fun z ↦ L (S z)) (𝓝[≠] v) (𝓝 (L (S v))) :=
    ((L.continuous.comp hS).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hDeriv : HasDerivAt (cauchyTransform T hT) (L (S v)) v := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply hLim.congr'
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Metric.ball_mem_nhds v (half_pos hr))] with z hzv hz
    have hzv' : z ≠ v := hzv
    have hβone : β z = 1 := β.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    have hβsupp : z ∈ tsupport (fun y ↦ β y) := by
      apply subset_tsupport
      change β z ≠ 0
      simp [hβone]
    have hzχ : ∀ x ∈ tsupport χ.test, z ≠ (x : ℂ) := hPole z hβsupp
    have hzT : z ∈ resolventDomain T := by
      rintro ⟨x, hx, rfl⟩
      exact hzχ x (cutoff_contains_distribution_support χ hx) rfl
    let χz : ResolventCutoff T z :=
      ⟨χ.test, χ.neighborhood, χ.isOpen_neighborhood, χ.contains_support, χ.equal_one, hzχ⟩
    have hzB : cauchyTransform T hT z = L (complexResolvent χ.test z hzχ) :=
      (cauchyTransform_eq_pairing T hT hzT χz).trans (pairing_complexResolvent χz).symm
    have hvB : cauchyTransform T hT v = L (complexResolvent χ.test v χ.misses_pole) :=
      (cauchyTransform_eq_pairing T hT hv χ).trans (pairing_complexResolvent χ).symm
    have hDifference : complexResolvent χ.test z hzχ - complexResolvent χ.test v χ.misses_pole =
        (z - v) • S z := by
      ext x
      change (complexResolvent χ.test z hzχ) x - (complexResolvent χ.test v χ.misses_pole) x =
        (z - v) * smoothResolventSlope χ.test β v (z, x)
      by_cases hx : x ∈ tsupport χ.test
      · simp only [complexResolvent_apply, smoothResolventSlope, hβone, one_mul]
        field_simp [sub_ne_zero.mpr (hzχ x hx), sub_ne_zero.mpr (χ.misses_pole x hx)]
        ring
      · have hχ0 := image_eq_zero_of_notMem_tsupport hx
        simp [complexResolvent_apply, smoothResolventSlope, hχ0]
    rw [slope_def_field, hzB, hvB, ← map_sub, hDifference, map_smul, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hzv']
  exact hDeriv.differentiableAt.differentiableWithinAt

end WP.V5.Task2.CriticalMoving.CauchyJump
