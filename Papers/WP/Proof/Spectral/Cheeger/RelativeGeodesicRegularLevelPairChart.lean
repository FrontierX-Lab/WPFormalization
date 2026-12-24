import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Smooth local coordinates for the transverse intersection of two scalar levels. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Topology

namespace WP.Spectral.RelativeGeodesic

private lemma linear_coeff_nonzero_exists {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) : ∃ w, L w ≠ 0 := by
  by_contra! h
  apply hL
  ext w
  exact h w

private lemma pair_coordinate_surjective {F G : ℂ →L[ℝ] ℝ} {v : ℂ}
    (hFv : F v ≠ 0) (hGv : G v = 0) (hG : G ≠ 0) : Function.Surjective (F.prod G) := by
  obtain ⟨w, hw⟩ := linear_coeff_nonzero_exists hG
  intro q
  let b := q.2 / G w
  let a := (q.1 - b * F w) / F v
  refine ⟨a • v + b • w, ?_⟩
  apply Prod.ext
  · change F (a • v + b • w) = q.1
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp [a]
    field_simp [hFv]
    ring
  · change G (a • v + b • w) = q.2
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hGv, mul_zero, zero_add]
    dsimp [b]
    exact div_mul_cancel₀ _ hw

/-- The level function and the signed boundary defining function provide
smooth coordinates when the level is transverse to a boundary tangent. -/
theorem exists_smooth_transverse_level_chart (f g : ℂ → ℝ) (x v : ℂ)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x)
    (hfv : fderiv ℝ f x v ≠ 0) (hgv : fderiv ℝ g x v = 0) (hgn : fderiv ℝ g x ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ (ℝ × ℝ),
      x ∈ e.source ∧ (∀ z : ℂ, e z = (f z, g z)) ∧
      ContDiffAt ℝ (⊤ : ℕ∞) e.symm (e x) := by
  let D := (fderiv ℝ f x).prod (fderiv ℝ g x)
  have hs : Function.Surjective D := pair_coordinate_surjective hfv hgv hgn
  have hd : Module.finrank ℝ ℂ = Module.finrank ℝ (ℝ × ℝ) := by
    rw [Complex.finrank_real_complex, Module.finrank_prod, Module.finrank_self]
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs
  let E := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  let F (z : ℂ) := (f z, g z)
  have hD : HasFDerivAt F (E : ℂ →L[ℝ] ℝ × ℝ) x := by
    change HasFDerivAt F D x
    exact (hf.differentiableAt (by simp)).hasFDerivAt.prodMk
      (hg.differentiableAt (by simp)).hasFDerivAt
  have hF : ContDiffAt ℝ (⊤ : ℕ∞) F x := hf.prodMk hg
  let e := hF.toOpenPartialHomeomorph F hD (by simp)
  have hx : x ∈ e.source := hF.mem_toOpenPartialHomeomorph_source hD (by simp)
  refine ⟨e, hx, fun _ => rfl, ?_⟩
  apply e.contDiffAt_symm (f₀' := E) (e.map_source hx)
  · rw [e.left_inv hx]
    exact hD
  · rw [e.left_inv hx]
    exact hF

/-- Along a smooth boundary arc, a nonzero derivative of the level function
and constant normal defining function give the two independent differentials. -/
theorem exists_smooth_level_chart_of_boundary_arc (f g : ℂ → ℝ) (q : ℝ → ℂ) (t : ℝ)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f (q t)) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g (q t))
    (hq : DifferentiableAt ℝ q t) (hF : deriv (f ∘ q) t ≠ 0)
    (hG : g ∘ q =ᶠ[𝓝 t] fun _ => 0) (hgn : fderiv ℝ g (q t) ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ (ℝ × ℝ),
      q t ∈ e.source ∧ (∀ z : ℂ, e z = (f z, g z)) ∧
      ContDiffAt ℝ (⊤ : ℕ∞) e.symm (e (q t)) := by
  have hdF := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hq.hasDerivAt
  have hdG := (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hq.hasDerivAt
  have h₀ : deriv (g ∘ q) t = 0 := by
    rw [Filter.EventuallyEq.deriv_eq hG, deriv_const]
  refine exists_smooth_transverse_level_chart f g (q t) (deriv q t) hf hg ?_ ?_ hgn
  · exact hdF.deriv ▸ hF
  · exact hdG.deriv ▸ h₀

/-- The level function at a regular point has a smooth ordinary coordinate
chart with the given function as its first coordinate. -/
theorem exists_smooth_interior_level_chart (f : ℂ → ℝ) (x : ℂ)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hfn : fderiv ℝ f x ≠ 0) :
    ∃ (g : ℂ →L[ℝ] ℝ) (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)),
      x ∈ e.source ∧ (∀ z : ℂ, e z = (f z, g z)) ∧
      ContDiffAt ℝ (⊤ : ℕ∞) e.symm (e x) := by
  obtain ⟨v, hv⟩ := linear_coeff_nonzero_exists hfn
  have hv0 : v ≠ 0 := by
    intro h
    apply hv
    rw [h, map_zero]
  let g := v.im • Complex.reCLM - v.re • Complex.imCLM
  have hg (w : ℂ) : g w = v.im * w.re - v.re * w.im := rfl
  have hgv : g v = 0 := by
    rw [hg]
    ring
  have hgn : g ≠ 0 := by
    intro he
    have h1 : g 1 = 0 := by rw [he]; rfl
    have hI : g Complex.I = 0 := by rw [he]; rfl
    rw [hg] at h1 hI
    simp only [Complex.one_re, Complex.one_im, mul_one, mul_zero, sub_zero] at h1
    simp only [Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_sub, neg_eq_zero] at hI
    exact hv0 (Complex.ext hI h1)
  refine ⟨g, exists_smooth_transverse_level_chart f g x v hf g.contDiff.contDiffAt hv ?_ ?_⟩
  · rw [g.hasFDerivAt.fderiv]
    exact hgv
  · rw [g.hasFDerivAt.fderiv]
    exact hgn

/-- A connected interval in the second coordinate of a regular level chart
pulls back to a connected arc in the original neighbourhood. A half-interval
covers the endpoint chart of a closed surface with boundary. -/
theorem isPreconnected_regular_level_chart_slice (e : OpenPartialHomeomorph ℂ (ℝ × ℝ))
    (r : ℝ) (I : Set ℝ) (hI : IsPreconnected I) (hT : ∀ t ∈ I, (r, t) ∈ e.target) :
    IsPreconnected (e.source ∩ e ⁻¹' ({r} ×ˢ I)) := by
  let γ : ℝ → ℂ := fun t => e.symm (r, t)
  have hc : ContinuousOn γ I := e.symm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hT
  have h := hI.image γ hc
  have he : γ '' I = e.source ∩ e ⁻¹' ({r} ×ˢ I) := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      change e.symm (r, t) ∈ e.source ∧ e (e.symm (r, t)) ∈ ({r} : Set ℝ) ×ˢ I
      refine ⟨e.map_target (hT t ht), ?_⟩
      rw [e.right_inv (hT t ht)]
      exact ⟨mem_singleton r, ht⟩
    · intro hz
      obtain ⟨hz, hF, ht⟩ := hz
      have hF' : (e z).1 = r := hF
      have hpair : (r, (e z).2) = e z := Prod.ext hF'.symm rfl
      exact ⟨(e z).2, ht, by dsimp [γ]; rw [hpair, e.left_inv hz]⟩
  rwa [he] at h

end WP.Spectral.RelativeGeodesic
