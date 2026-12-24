import Papers.WP.Proof.Geometry.RelativeSupportingHalfplanes
import Papers.WP.Proof.Geometry.KleinHomeomorph

noncomputable section
open scoped UpperHalfPlane
open Set Metric

namespace WP.Geometry.HyperbolicGaussBonnet

open WP.Geometry.RelativeSupportingHalfplanes

variable {ι : Type*}

/-- A closed set in the original upper half-plane maps to a relatively closed Klein set.
Only its genuine upper-half-plane frontier supplies the finite supporting lines. -/
theorem klein_image_eq_finite_supporting_halfplanes (C : Set ℍ) (o : ℍ)
    (F : Finset ι) (ℓ : ι → ℂ →ᴬ[ℝ] ℝ) (hc : IsClosed C) (ho : o ∈ C)
    (hsupport : ∀ i ∈ F, ∀ x ∈ C, ℓ i (klein x) ≤ 0)
    (hstrict : ∀ i ∈ F, ℓ i (klein o) < 0)
    (hfront : ∀ x ∈ frontier C, ∃ i ∈ F, ℓ i (klein x) = 0) :
    klein '' C = ball (0 : ℂ) 1 ∩ ⋂ i ∈ F, {w | ℓ i w ≤ 0} := by
  have he : (Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' (klein '' C) =
      kleinHomeomorph '' C := by
    ext p
    constructor
    · rintro ⟨x, hx, hxp⟩
      exact ⟨x, hx, Subtype.ext hxp⟩
    · rintro ⟨x, hx, hxp⟩
      exact ⟨x, hx, congrArg Subtype.val hxp⟩
  apply eq_inter_finite_halfspaces_of_relative_frontier
    (ball (0 : ℂ) 1) (klein '' C) (klein o) F ℓ isOpen_ball (convex_ball _ _)
  · rintro w ⟨x, _, rfl⟩
    simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one x
  · rw [he]
    exact kleinHomeomorph.isClosedMap C hc
  · exact ⟨o, ho, rfl⟩
  · rintro i hi w ⟨x, hx, rfl⟩
    exact hsupport i hi x hx
  · exact hstrict
  · intro p hp
    rw [he, ← kleinHomeomorph.image_frontier C] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact hfront x hx

/-- Pointwise recognition uses the same original set and Klein map, without changing
the definition of geodesic convexity or asserting any finite polygon/characteristic map. -/
theorem mem_iff_finite_klein_supporting_halfplanes (C : Set ℍ) (o : ℍ)
    (F : Finset ι) (ℓ : ι → ℂ →ᴬ[ℝ] ℝ) (hc : IsClosed C) (ho : o ∈ C)
    (hsupport : ∀ i ∈ F, ∀ x ∈ C, ℓ i (klein x) ≤ 0)
    (hstrict : ∀ i ∈ F, ℓ i (klein o) < 0)
    (hfront : ∀ x ∈ frontier C, ∃ i ∈ F, ℓ i (klein x) = 0) (x : ℍ) :
    x ∈ C ↔ ∀ i ∈ F, ℓ i (klein x) ≤ 0 := by
  constructor
  · exact fun hx i hi => hsupport i hi x hx
  · intro hx
    have hm : klein x ∈ klein '' C := by
      rw [klein_image_eq_finite_supporting_halfplanes C o F ℓ hc ho hsupport hstrict hfront]
      refine ⟨?_, mem_iInter.mpr fun i => mem_iInter.mpr fun hi => hx i hi⟩
      simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one x
    obtain ⟨y, hy, hyx⟩ := hm
    exact klein_injective hyx ▸ hy

end WP.Geometry.HyperbolicGaussBonnet
