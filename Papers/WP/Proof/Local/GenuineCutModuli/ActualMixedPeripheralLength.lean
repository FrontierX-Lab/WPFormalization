import Papers.WP.Proof.Local.BorderedWP.Representations
import Papers.WP.Proof.Geometry.HyperbolicAxisClassification
import Papers.WP.Proof.Local.CuspLabels.Axial
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.PeripheralBorel

/-! Physical translation length reads every original external boundary
coordinate, including an original zero cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

/-- Actual parabolic holonomy has zero infimal hyperbolic displacement. -/
theorem original_physicalLength_of_parabolic {a : PSL2} (h : IsParabolicPSL a) :
    physicalLength a = 0 := by
  obtain ⟨A,rfl,hA⟩ := h
  have hd : (Matrix.trace A.val)^2 - 4 = 0 := by
    simpa only [Matrix.discr_fin_two,A.property,mul_one] using hA.2
  have hTrace : Matrix.trace A.val = 2 ∨ Matrix.trace A.val = -2 :=
    (sq_eq_sq_iff_eq_or_eq_neg).mp (by linarith only [hd])
  let S := range fun z : ℍ => dist z (A • z)
  change sInf S = 0
  have hLower : 0 ∈ lowerBounds S := by
    rintro _ ⟨z,rfl⟩
    exact dist_nonneg
  have hBound : BddBelow S := ⟨0,hLower⟩
  refine le_antisymm ?_ (le_csInf (range_nonempty _) hLower)
  by_contra! hPos
  have hSmall : ∃ z : ℍ, dist z (A • z) < sInf S := by
    rcases hTrace with ht | ht
    · exact exists_small_displacement_of_trace_two A ht _ hPos
    · have hNeg : Matrix.trace (-A).val = 2 := by
        simpa using congrArg Neg.neg ht
      obtain ⟨z,hz⟩ := exists_small_displacement_of_trace_two (-A) hNeg _ hPos
      rw [neg_smul] at hz
      exact ⟨z,hz⟩
  obtain ⟨z,hz⟩ := hSmall
  exact (not_lt_of_ge (csInf_le hBound (mem_range_self z))) hz

/-- Both positive boundaries and zero cusps read the same physical
length functions on the original mixed slice. -/
theorem original_mixed_peripheral_physicalLength
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (ρ : BorderedWP.MarkedRepresentation P L) (i : Fin n) :
    physicalLength (ρ.val.hom (P.generator i)) = L i := by
  rcases lt_or_eq_of_le (ρ.property.nonnegative i) with hp | hz
  · exact ρ.property.boundary_length i hp
  · have hP : IsParabolicPSL (ρ.val.hom (P.generator i)) :=
      (ρ.property.cusps _).mpr ⟨i,1,1,hz.symm,one_ne_zero,by simp⟩
    exact (original_physicalLength_of_parabolic hP).trans hz

/-- Absolute trace records the exact parabolic boundary at two. -/
theorem original_abs_trace_two_of_parabolic {a : PSL2} (h : IsParabolicPSL a) :
    originalAbsoluteTrace a = 2 := by
  obtain ⟨A,rfl,hA⟩ := h
  rw [originalAbsoluteTrace_project]
  have hd : (Matrix.trace A.val)^2 - 4 = 0 := by
    simpa only [Matrix.discr_fin_two,A.property,mul_one] using hA.2
  have hTrace : Matrix.trace A.val = 2 ∨ Matrix.trace A.val = -2 :=
    (sq_eq_sq_iff_eq_or_eq_neg).mp (by linarith only [hd])
  rcases hTrace with ht | ht <;> norm_num [ht]

/-- Absolute trace of an actual positive-period axis is strictly above
the parabolic boundary. -/
theorem original_abs_trace_gt_two_of_axial {a : PSL2}
    (h : WP.V5.Local.BasedCarrier.IsAxial a) :
    2 < originalAbsoluteTrace a := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective a
  rw [originalAbsoluteTrace_project]
  exact (WP.V5.Local.BasedCarrier.isAxial_mk_iff A).mp h

theorem original_abs_trace_of_inverse (a : PSL2) :
    originalAbsoluteTrace a⁻¹ = originalAbsoluteTrace a := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective a
  rw [← QuotientGroup.mk_inv,originalAbsoluteTrace_project,originalAbsoluteTrace_project,
    WP.Geometry.HyperbolicModel.Axial.Uniqueness.trace_inv]

theorem original_abs_trace_of_conjugate (a d : PSL2) :
    originalAbsoluteTrace (d * a * d⁻¹) = originalAbsoluteTrace a := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨D,rfl⟩ := QuotientGroup.mk_surjective d
  rw [← QuotientGroup.mk_inv,← QuotientGroup.mk_mul,← QuotientGroup.mk_mul,
    originalAbsoluteTrace_project,originalAbsoluteTrace_project,trace_conjugate]

/-- Dirichlet branch tests are unchanged by actual signed base changes
of primitive words. -/
theorem original_abs_trace_of_signed_conjugate {Γ : SurfaceGroup} {a b : Deck Γ}
    (h : WP.V5.Local.Joint.pslConjugateOrInverse a b) :
    originalAbsoluteTrace (b : PSL2) = originalAbsoluteTrace (a : PSL2) := by
  obtain ⟨d,hd | hd⟩ := h
  · rw [hd]
    exact original_abs_trace_of_conjugate (a : PSL2) (d : PSL2)
  · rw [hd]
    exact (original_abs_trace_of_conjugate (a : PSL2)⁻¹ (d : PSL2)).trans
      (original_abs_trace_of_inverse (a : PSL2))

end WP.V5.Local.BorderedSource
