import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReflectionCompactCutoffBound
import Papers.WP.Proof.Spectral.Funnel.SchulzeReflection.SourceFamily
import Papers.WP.Proof.Geometry.ParabolicCylinderCoordinates

/-! The full two-sided capped normalized reflection cells have compact
physical lifts on each compact waist interval. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicCusps WP.V5.Spectral.SchulzeReflection

/-- The positive reflection representative reflects only the real
coordinate, preserving the original physical height. -/
def positiveReflectionRepresentative (z : ℍ) : ℍ := ⟨⟨|z.re|,z.im⟩,z.im_pos⟩

/-- All retained lifts in the actual normalized period rectangle stay
in a single compact subset after the three ordinary physical caps. -/
theorem exists_uniform_compact_reflection_cell_caps (S : Set ℝ) (hS : IsCompact S)
    (hS₀ : S.Nonempty) (hSpos : S ⊆ Ici 0) (Y Q A : ℝ) (hY : 0 < Y) (hQ : 0 < Q) (hA : 0 < A) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ s ∈ S, ∀ z : ℍ,
      |z.re| ≤ 1 → z.im ≤ Y → |z.re| * (2*radius s - |z.re|) ≤ z.im^2 →
      z.im ≤ Q*(z.re^2+z.im^2) →
      1-2*radius s ≤ (1-|z.re|)^2+z.im^2 →
      A ≤ ‖((positiveReflectionRepresentative z : ℂ)-1)^2 -
        ((1-2*radius s : ℝ) : ℂ)‖ / (radius s * z.im) → z ∈ K := by
  obtain ⟨s₀,_,hMin⟩ := hS.exists_isMinOn hS₀ radius_continuous.continuousOn
  let r := radius s₀
  have hr : 0 < r := radius_pos s₀
  obtain ⟨ε,hε,hHeight⟩ := reflected_cell_cutoff_uniform_height r Y Q A hr hY hQ hA
  let B := Icc (-1 : ℝ) 1 ×ˢ Icc (Real.log ε) (Real.log Y)
  let K := horizontalCoordinates.symm '' B
  refine ⟨K,(isCompact_Icc.prod isCompact_Icc).image horizontalCoordinates.symm.continuous,?_⟩
  intro s hs z hx hy hCell hQz hCore hA'
  let w := positiveReflectionRepresentative z
  have hR : radius s ≤ 1 / 2 := by
    rcases eq_or_lt_of_le (mem_Ici.mp (hSpos hs)) with h | h
    · rw [← h,radius_zero]
    · exact (radius_lt_half s h).le
  have hFloor : ε ≤ z.im := by
    apply hHeight (radius s) w (hMin hs) hR (abs_nonneg _) hx hy hCell _ hCore hA'
    change z.im ≤ Q*(|z.re|^2+z.im^2)
    simpa only [sq_abs] using hQz
  refine ⟨horizontalCoordinates z,?_,horizontalCoordinates.symm_apply_apply z⟩
  exact ⟨abs_le.mp hx,Real.log_le_log hε hFloor,Real.log_le_log z.im_pos hy⟩

end WP.V5.Spectral.SchulzeExact
