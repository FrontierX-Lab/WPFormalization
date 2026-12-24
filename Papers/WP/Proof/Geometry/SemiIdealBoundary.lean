import Papers.WP.Proof.Geometry.SemiIdealGeodesics
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open scoped UpperHalfPlane
open Set MeasureTheory

namespace WP.Geometry.HyperbolicGaussBonnet

theorem volume_coe_preimage_null {s : Set ℂ} (hs : volume s = 0) :
    volume (UpperHalfPlane.coe ⁻¹' s) = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  have h : volume (UpperHalfPlane.coe '' (UpperHalfPlane.coe ⁻¹' s)) = 0 :=
    measure_mono_null (image_preimage_subset _ _) hs
  rw [Measure.restrict_eq_zero.mpr h, lintegral_zero_measure]

theorem volume_vertical_line (x : ℝ) : volume {z : ℍ | z.re = x} = 0 := by
  have h : volume {z : ℂ | z.re = x} = 0 := by
    have he : {z : ℂ | z.re = x} =
        Complex.measurableEquivRealProd ⁻¹' ({x} ×ˢ (univ : Set ℝ)) := by
      ext z
      simp [Complex.measurableEquivRealProd]
    rw [he]
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((measurableSet_singleton x).prod MeasurableSet.univ).nullMeasurableSet]
    change (volume.prod volume) ({x} ×ˢ (univ : Set ℝ)) = 0
    rw [Measure.prod_prod]
    simp
  exact volume_coe_preimage_null h

theorem volume_semicircle (c R : ℝ) (hR : 0 ≤ R) :
    volume {z : ℍ | (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2} = 0 := by
  have h : {z : ℍ | (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2} ⊆
      UpperHalfPlane.coe ⁻¹' Metric.sphere (c : ℂ) R := by
    intro z hz
    change dist (z : ℂ) (c : ℂ) = R
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hR, Complex.sq_norm]
    simpa [Complex.normSq_apply, sq] using hz
  exact measure_mono_null h (volume_coe_preimage_null (Measure.addHaar_sphere volume (c : ℂ) R))

/-- The closed version includes all three genuine geodesic boundary arcs. -/
def closedSemiIdealTriangle (c R a b : ℝ) : Set ℍ :=
  {z | c + R * Real.cos b ≤ z.re ∧ z.re ≤ c + R * Real.cos a ∧
    R ^ 2 ≤ (z.re - c) ^ 2 + z.im ^ 2}

theorem isClosed_closedSemiIdealTriangle (c R a b : ℝ) :
    IsClosed (closedSemiIdealTriangle c R a b) := by
  change IsClosed ({z : ℍ | c + R * Real.cos b ≤ z.re} ∩
    ({z : ℍ | z.re ≤ c + R * Real.cos a} ∩
      {z : ℍ | R ^ 2 ≤ (z.re - c) ^ 2 + z.im ^ 2}))
  apply IsClosed.inter (isClosed_le continuous_const UpperHalfPlane.continuous_re)
  exact (isClosed_le UpperHalfPlane.continuous_re continuous_const).inter
    (isClosed_le continuous_const (by fun_prop))

theorem closedSemiIdealTriangle_ae_eq (c R a b : ℝ) (hR : 0 ≤ R) :
    closedSemiIdealTriangle c R a b =ᵐ[volume] semiIdealTriangle c R a b := by
  have hsub : semiIdealTriangle c R a b ⊆ closedSemiIdealTriangle c R a b :=
    fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩
  apply (ae_le_set.mpr ?_).antisymm hsub.eventuallySubset
  have hboundary : closedSemiIdealTriangle c R a b \ semiIdealTriangle c R a b ⊆
      ({z : ℍ | z.re = c + R * Real.cos b} ∪ {z : ℍ | z.re = c + R * Real.cos a}) ∪
        {z : ℍ | (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2} := by
    intro z hz
    by_cases hleft : z.re = c + R * Real.cos b
    · exact Or.inl (Or.inl hleft)
    by_cases hright : z.re = c + R * Real.cos a
    · exact Or.inl (Or.inr hright)
    right
    by_contra hcircle
    exact hz.2 ⟨lt_of_le_of_ne hz.1.1 (Ne.symm hleft),
      lt_of_le_of_ne hz.1.2.1 hright, lt_of_le_of_ne hz.1.2.2 (Ne.symm hcircle)⟩
  exact measure_mono_null hboundary (measure_union_null
    (measure_union_null (volume_vertical_line _) (volume_vertical_line _))
    (volume_semicircle c R hR))

theorem volume_closedSemiIdealTriangle (c R a b : ℝ) (hR : 0 < R)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    volume (closedSemiIdealTriangle c R a b) = ENNReal.ofReal (b - a) := by
  rw [measure_congr (closedSemiIdealTriangle_ae_eq c R a b hR.le)]
  exact volume_semiIdealTriangle c R a b hR ha hab hb

end WP.Geometry.HyperbolicGaussBonnet
