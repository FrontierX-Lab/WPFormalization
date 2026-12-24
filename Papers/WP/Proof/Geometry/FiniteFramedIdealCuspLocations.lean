import Papers.WP.Proof.Geometry.HoroballKleinBoundary
import Papers.WP.Proof.Geometry.ActualIdealCuspClassEquivalence
import Papers.WP.Proof.Geometry.ParabolicClosedHeight

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicDirichlet

/-- A finite TRUE cover of any given domain locates all its ideal limit points.
No polygon/cycle is chosen and no whole-group area assumption is used. -/
theorem ideal_in_finite_framed_height_cover {ι : Type*} [Finite ι]
    (D K : Set ℍ) (hK : IsCompact K) (P : ι → SL(2, ℝ)) (Y : ι → ℝ)
    (hY : ∀ i, 0 < Y i)
    (hcover : D ⊆ K ∪ ⋃ i, {x : ℍ | Y i < ((P i)⁻¹ • x).im})
    (v : ℂ) (hv : v ∈ closure (klein '' D)) (hvnorm : ‖v‖ = 1) :
    ∃ i, v ∈ closure (klein '' {x : ℍ | Y i < ((P i)⁻¹ • x).im}) ∧
      v = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I := by
  have hsub : klein '' D ⊆ klein '' K ∪
      ⋃ i, klein '' {x : ℍ | Y i < ((P i)⁻¹ • x).im} := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hcover hx with hxK | hxH
    · exact Or.inl ⟨x, hxK, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxH
      exact Or.inr (mem_iUnion.mpr ⟨i, x, hi, rfl⟩)
  have hm := closure_mono hsub hv
  rw [closure_union, (hK.image continuous_klein).isClosed.closure_eq,
    closure_iUnion_of_finite] at hm
  rcases hm with hmK | hmH
  · obtain ⟨x, _, hx⟩ := hmK
    have hh := klein_norm_lt_one x
    rw [hx, hvnorm] at hh
    exact False.elim (lt_irrefl _ hh)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hmH
    exact ⟨i, hi, ideal_mem_closure_klein_framed_height (P i) (Y i) (hY i) v hvnorm hi⟩

/-- The closed original displacement horoball has the same unique ideal pole.
The only new step is its containment in a positive lower open framed horoball. -/
theorem ideal_mem_closed_displacement_klein_eq_pole (P A : SL(2, ℝ)) (q e : ℝ)
    (hq : q ≠ 0) (he : 0 < e)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (v : ℂ) (hvnorm : ‖v‖ = 1)
    (hv : v ∈ closure (klein '' {x : ℍ | dist x (A • x) ≤ 2 * e})) :
    v = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I := by
  let cut := |q| / (2 * Real.sinh e)
  have hcut : 0 < cut := div_pos (abs_pos.mpr hq)
    (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he))
  have hsub : {x : ℍ | dist x (A • x) ≤ 2 * e} ⊆
      {x : ℍ | cut / 2 < (P⁻¹ • x).im} := by
    intro x hx
    have ht := (parabolic_closed_displacement_coordinate_height P A q hform hq e he x).mp hx
    change Real.log cut ≤ Real.log (P⁻¹ • x).im at ht
    have hh := (Real.log_le_log_iff hcut (P⁻¹ • x).im_pos).mp ht
    change cut / 2 < (P⁻¹ • x).im
    linarith
  exact ideal_mem_closure_klein_framed_height P (cut / 2) (by positivity) v hvnorm
    (closure_mono (image_mono hsub) hv)

/-- The actual frame pole really is fixed by its original signed parabolic matrix. -/
theorem framed_parabolic_klein_pole_fixed (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
        (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I := by
  have hcoeff (B : SL(2, ℝ)) (i j : Fin 2) :
      (Matrix.SpecialLinearGroup.mapGL ℝ B) i j = B i j := rfl
  have hneg (B : SL(2, ℝ)) (i j : Fin 2) : (-B) i j = -(B i j) := rfl
  have hI : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (inFrame P A)) Complex.I =
      Complex.I := by
    rcases hform with h | h
    all_goals
      rw [h]
      dsimp only [kleinAction, fractionalAffine, kleinActionDenom, kleinActionNumer]
      simp_rw [hcoeff]
    all_goals try simp_rw [hneg]
    all_goals norm_num [unipotent]
    all_goals apply Complex.ext <;> norm_num
  have hh := klein_conjugate_fixes P (inFrame P A) Complex.I (by simp) hI
  have he : P * inFrame P A * P⁻¹ = A := by
    dsimp only [inFrame]
    group
  rwa [he] at hh

end WP.Geometry.HyperbolicDirichlet
