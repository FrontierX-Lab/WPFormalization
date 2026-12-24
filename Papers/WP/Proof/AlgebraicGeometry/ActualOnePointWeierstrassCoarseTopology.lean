import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCoarseCurvature
import Papers.WP.Proof.Geometry.OnePointMobiusTopology
import Mathlib.Topology.Algebra.Polynomial

/-! The topology of the coarse coordinate on genuine nonzero short coefficients. -/

noncomputable section
set_option autoImplicit false

open Filter Set Topology
open WP.Geometry.FubiniStudy WP.Geometry.OnePointMobiusTopology
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

/-- At least one of the two original short coefficients is nonzero. -/
abbrev NonzeroMarkedShortCoefficients := {p : ℂ × ℂ // p.1 ≠ 0 ∨ p.2 ≠ 0}

/-- The projective coarse coordinate with its genuine coefficient-domain topology. -/
def markedShortCoefficientReadout (p : NonzeroMarkedShortCoefficients) : OnePoint ℂ :=
  markedShortCoarseReadout p.val.1 p.val.2

private theorem reciprocalChart_eq_reciprocal :
    onePointReciprocalChart = reciprocal ∘ (OnePoint.some : ℂ → OnePoint ℂ) := rfl

theorem continuous_markedShortCoefficientReadout : Continuous markedShortCoefficientReadout := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hfst : Continuous (fun q : NonzeroMarkedShortCoefficients => q.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous (fun q : NonzeroMarkedShortCoefficients => q.val.2) :=
    continuous_snd.comp continuous_subtype_val
  rcases p.property with hA | hB
  · have hRatio := (hsnd.pow 2).continuousAt.div (hfst.pow 3).continuousAt (pow_ne_zero 3 hA)
    apply (OnePoint.continuous_coe.continuousAt.comp hRatio).congr_of_eventuallyEq
    have hp : ∀ᶠ q in 𝓝 p, q.val.1 ≠ 0 :=
      (hfst.continuousAt (x := p)).tendsto.eventually (eventually_ne_nhds hA)
    filter_upwards [hp] with q hq
    simp [markedShortCoefficientReadout, markedShortCoarseReadout, hq]
  · have hRatio := (hfst.pow 3).continuousAt.div (hsnd.pow 2).continuousAt (pow_ne_zero 2 hB)
    have hChart : Continuous onePointReciprocalChart := by
      rw [reciprocalChart_eq_reciprocal]
      exact continuous_reciprocal.comp OnePoint.continuous_coe
    apply (hChart.continuousAt.comp hRatio).congr_of_eventuallyEq
    have hp : ∀ᶠ q in 𝓝 p, q.val.2 ≠ 0 :=
      (hsnd.continuousAt (x := p)).tendsto.eventually (eventually_ne_nhds hB)
    filter_upwards [hp] with q hq
    exact markedShortCoarseReadout_reciprocalChart _ _ hq

private theorem isQuotientMap_complexPow (n : ℕ) (hn : 0 < n) :
    IsQuotientMap (fun z : ℂ => z ^ n) :=
  (isClosedMap_pow ℂ n).isQuotientMap (continuous_id.pow n)
    (fun z => IsAlgClosed.exists_pow_nat_eq z hn)

/-- The quotient topology is determined by the two original fourth and sixth coefficient charts. -/
theorem isQuotientMap_markedShortCoefficientReadout :
    IsQuotientMap markedShortCoefficientReadout := by
  refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen ?_, ?_⟩
  · intro s
    refine ⟨?_, fun hs => hs.preimage continuous_markedShortCoefficientReadout⟩
    intro hs
    let fourth (z : ℂ) : NonzeroMarkedShortCoefficients := ⟨(1, z), Or.inl one_ne_zero⟩
    let sixth (z : ℂ) : NonzeroMarkedShortCoefficients := ⟨(z, 1), Or.inr one_ne_zero⟩
    have hcFourth : Continuous fourth :=
      (continuous_const.prodMk continuous_id).subtype_mk _
    have hcSixth : Continuous sixth :=
      (continuous_id.prodMk continuous_const).subtype_mk _
    let finite := (OnePoint.some : ℂ → OnePoint ℂ)
    have hFourth : IsOpen ((fun z : ℂ => z ^ 2) ⁻¹' (finite ⁻¹' s)) := by
      convert hs.preimage hcFourth using 1
      ext z
      simp only [mem_preimage, finite, fourth, markedShortCoefficientReadout,
        markedShortCoarseReadout_fourthChart]
    have hSixth :
        IsOpen ((fun z : ℂ => z ^ 3) ⁻¹' (onePointReciprocalChart ⁻¹' s)) := by
      convert hs.preimage hcSixth using 1
      ext z
      simp only [mem_preimage, sixth, markedShortCoefficientReadout, sixthNormalizedCoarseReadout]
    have hsFourth :=
      (isQuotientMap_complexPow 2 (by decide)).isCoinducing.isOpen_preimage.mp hFourth
    have hsSixth := (isQuotientMap_complexPow 3 (by decide)).isCoinducing.isOpen_preimage.mp hSixth
    have hoFourth : IsOpen (finite '' (finite ⁻¹' s)) := OnePoint.isOpenMap_coe _ hsFourth
    have hoSixth : IsOpen (onePointReciprocalChart '' (onePointReciprocalChart ⁻¹' s)) := by
      rw [reciprocalChart_eq_reciprocal, Set.image_comp]
      exact (reciprocalHomeomorph (K := ℂ)).isOpenMap _ (OnePoint.isOpenMap_coe _ hsSixth)
    convert hoFourth.union hoSixth using 1
    ext z
    constructor
    · intro hz
      cases z with
      | infty =>
        right
        exact ⟨0, by simpa [onePointReciprocalChart] using hz, by simp [onePointReciprocalChart]⟩
      | coe w => exact Or.inl ⟨w, hz, rfl⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) <;> exact hw
  · intro z
    obtain ⟨A, B, hp, hz⟩ := exists_markedShortCoarseReadout z
    exact ⟨⟨(A, B), hp⟩, hz⟩

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
