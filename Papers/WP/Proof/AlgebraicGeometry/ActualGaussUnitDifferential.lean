import Papers.WP.Proof.AlgebraicGeometry.ActualStableValuationCoefficient

/-! An affine source chart through a Gauss centre carries a differential
whose coefficient is a unit in the prescribed Gauss frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open TensorProduct KaehlerDifferential
open scoped nonZeroDivisors TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {V : Type} [CommRing V] {K : Type} [Field K] [Algebra V K]
  {g n : ℕ} {F : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n}
  {x : F.prestable.curve} (C : ActualStableGaussCentre K F x)

namespace ActualStableGaussCentre

private theorem denominator {A : Type} [CommRing A] (φ : A →+* C.B)
    (hs : φ.SurjectiveOnStalks)
    (h : ∀ r, C.derivative (φ r) ∈ maximalIdeal C.B) (z : C.B) :
    C.derivative z ∈ maximalIdeal C.B := by
  obtain ⟨a,b,c,hc,hb,he⟩ := RingHom.surjectiveOnStalks_iff_forall_ideal.mp hs
    (maximalIdeal C.B) (maximalIdeal.isMaximal C.B).ne_top z
  have hn : c ≠ 0 := by
    rintro rfl
    exact hc (Ideal.zero_mem _)
  rw [mul_assoc] at he
  have eq : φ b * z = φ a := mul_left_cancel₀ hn he
  have hm : φ b * C.derivative z ∈ maximalIdeal C.B := by
    have hd := congrArg C.derivative eq
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hd
    rw [eq_sub_of_add_eq hd]
    exact (maximalIdeal C.B).sub_mem (h a) (Ideal.mul_mem_left _ _ (h b))
  exact ((maximalIdeal.isMaximal C.B |>.isPrime).mem_or_mem hm).resolve_left hb

/-- Some original affine coordinate differentiates to a unit already in the
valuation ring of the chosen component. -/
theorem unitDerivative (U : F.prestable.curve.affineOpens) (hu : C.b ⁻¹ᵁ U.val = ⊤) :
    ∃ r, IsUnit (C.derivative (affineTargetSectionMap C.b hu r)) := by
  let φ := affineTargetSectionMap C.b hu
  have hp : SurjectiveOnStalks (Spec.map φ ≫ U.property.fromSpec) := by
    unfold φ
    rw [specMap_affineTargetSectionMap]
    infer_instance
  have hs : SurjectiveOnStalks (Spec.map φ) := SurjectiveOnStalks.of_comp _ U.property.fromSpec
  by_contra! h
  have hh (r) : C.derivative (φ r) ∈ maximalIdeal C.B := h r
  have H (ω : Ω[C.B⁄V]) : C.frame ω ∈ maximalIdeal C.B := by
    have hm : ω ∈ Submodule.span C.B (Set.range (D V C.B)) := by
      rw [span_range_derivation]
      trivial
    induction hm using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨r,rfl⟩ := hb
      exact C.denominator φ.hom (SurjectiveOnStalks.Spec_iff.mp hs) hh r
    | zero => exact (map_zero C.frame).symm ▸ Ideal.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
    | smul a b _ hb => rw [map_smul]; exact Ideal.mul_mem_left _ _ hb
  have h1 := H (C.frame.symm 1)
  rw [LinearEquiv.apply_symm_apply] at h1
  exact (show ¬IsUnit (1 : C.B) from h1) isUnit_one

end ActualStableGaussCentre

end WP.AlgebraicGeometry.MarkedCurves
