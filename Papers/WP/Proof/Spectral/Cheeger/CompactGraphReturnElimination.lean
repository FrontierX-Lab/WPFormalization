import Papers.WP.Proof.Spectral.Cheeger.CompactGraphSlide
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The graph portion of a return can be pushed just past its reference
rail in any open neighborhood containing the old vertical tracks. -/

noncomputable section
set_option autoImplicit false

open Metric Set
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- Replace a two-crossing graph return by a smooth graph lying strictly
on the other side of the rail on this compact interval. The pointwise
vertical tracks stay in the prescribed open neighborhood. -/
theorem exists_smooth_graph_removing_two_return_crossings
    {a u v b : ℝ} (hau : a < u) (huv : u < v) (hvb : v < b)
    (f rail : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hRail : ContDiff ℝ ∞ rail)
    (hU : f u = rail u) (hV : f v = rail v)
    (hBetween : ∀ x ∈ Ioo u v, rail x < f x)
    (hBeforeAfter : ∀ x ∈ Icc a b, x ∉ Icc u v → f x < rail x)
    (O : Set (ℝ × ℝ)) (hO : IsOpen O) (hTrack : graphSlideTrack a b f rail ⊆ O) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ EqOn f g (Ioo a b)ᶜ ∧
      (∀ x ∈ Icc a b, f x = rail x ↔ x = u ∨ x = v) ∧
      (∀ x ∈ Icc a b, g x < rail x) ∧ graphSlideTrack a b f g ⊆ O := by
  let T := graphSlideTrack a b f rail
  have hT : IsCompact T := (isCompact_Icc.prod isCompact_Icc).image
    (continuous_fst.prodMk ((hf.continuous.comp continuous_fst).add
      (continuous_snd.mul ((hRail.sub hf).continuous.comp continuous_fst))))
  obtain ⟨ε, hε, hThick⟩ := hT.exists_thickening_subset_open hO hTrack
  let shift := ε / 2
  have hShift : 0 < shift := half_pos hε
  let ψ (x : ℝ) := Real.smoothTransition ((x - a) / (u - a)) *
    Real.smoothTransition ((b - x) / (b - v))
  have hψ : ContDiff ℝ ∞ ψ := by dsimp only [ψ]; fun_prop
  have hψNonneg (x : ℝ) : 0 ≤ ψ x :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hψle (x : ℝ) : ψ x ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _)).trans (by simpa only [one_mul] using Real.smoothTransition.le_one _)
  have hψZero (x : ℝ) (hx : x ∉ Ioo a b) : ψ x = 0 := by
    have h : x ≤ a ∨ b ≤ x := by simpa only [mem_Ioo, not_and_or, not_lt] using hx
    rcases h with h | h
    · simp only [ψ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hau.le)), zero_mul]
    · simp only [ψ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hvb.le)), mul_zero]
  have hψOne (x : ℝ) (hx : x ∈ Icc u v) : ψ x = 1 := by
    have h₁ : 1 ≤ (x - a) / (u - a) := (le_div_iff₀ (sub_pos.mpr hau)).mpr (by linarith [hx.1])
    have h₂ : 1 ≤ (b - x) / (b - v) := (le_div_iff₀ (sub_pos.mpr hvb)).mpr (by linarith [hx.2])
    simp only [ψ, Real.smoothTransition.one_of_one_le h₁, Real.smoothTransition.one_of_one_le h₂, one_mul]
  let g (x : ℝ) := f x + ψ x * (rail x - f x - shift)
  have hg : ContDiff ℝ ∞ g := hf.add (hψ.mul ((hRail.sub hf).sub contDiff_const))
  refine ⟨g, hg, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [g, hψZero x hx, zero_mul, add_zero]
  · intro x hx
    constructor
    · intro h
      by_contra! hEnds
      by_cases hInside : x ∈ Icc u v
      · have hMid : x ∈ Ioo u v := ⟨lt_of_le_of_ne hInside.1 (fun h => hEnds.1 h.symm),
          lt_of_le_of_ne hInside.2 hEnds.2⟩
        exact (hBetween x hMid).ne' h
      · exact (hBeforeAfter x hx hInside).ne h
    · rintro (rfl | rfl)
      · exact hU
      · exact hV
  · intro x hx
    have hGap : rail x - g x = (1 - ψ x) * (rail x - f x) + ψ x * shift := by
      dsimp only [g]
      ring
    have hGapPos : 0 < rail x - g x := by
      rw [hGap]
      by_cases hOne : ψ x = 1
      · simpa only [hOne, sub_self, zero_mul, zero_add, one_mul] using hShift
      · have hNotInside : x ∉ Icc u v := fun h => hOne (hψOne x h)
        have hStrict : ψ x < 1 := lt_of_le_of_ne (hψle x) hOne
        exact add_pos_of_pos_of_nonneg
          (mul_pos (sub_pos.mpr hStrict) (sub_pos.mpr (hBeforeAfter x hx hNotInside)))
          (mul_nonneg (hψNonneg x) hShift.le)
    exact sub_pos.mp hGapPos
  · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    let ref : ℝ × ℝ := (x, f x + (t * ψ x) * (rail x - f x))
    have htψ : t * ψ x ∈ Icc 0 1 :=
      ⟨mul_nonneg ht.1 (hψNonneg _), (mul_le_mul_of_nonneg_right ht.2 (hψNonneg _)).trans
        (by simpa only [one_mul] using hψle x)⟩
    have hRef : ref ∈ T := ⟨(x, t * ψ x), ⟨hx, htψ⟩, rfl⟩
    apply hThick (Metric.ball_subset_thickening hRef ε ?_)
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa only [ref, dist_self] using hε, ?_⟩
    change dist (f x + t * (g x - f x)) (f x + t * ψ x * (rail x - f x)) < ε
    rw [Real.dist_eq, show f x + t * (g x - f x) - (f x + t * ψ x * (rail x - f x)) =
      -(t * ψ x * shift) by dsimp only [g]; ring, abs_neg,
      abs_of_nonneg (mul_nonneg htψ.1 hShift.le)]
    exact (mul_le_of_le_one_left hShift.le htψ.2).trans_lt (half_lt_self hε)


end WP.Spectral.RelativeGeodesic
