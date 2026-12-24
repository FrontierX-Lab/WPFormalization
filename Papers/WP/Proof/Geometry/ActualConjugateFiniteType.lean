import Papers.WP.Proof.Geometry.ActualConjugateSurfaceInvariants

/-! The original finite type is unchanged by reading a cusp in its literal SL frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel CompleteFiniteType HyperbolicCollar

/-- The actual genus and primitive cusp count are unchanged by the original normalized frame. -/
theorem conjugate_complete_finite_type (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (P : SL(2, ℝ))
    (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    let H := conjugatedGroup Γ P
    letI : DiscreteTopology H := conjugatedGroup_discrete Γ P
    letI : IsCancelSMul H ℍ := conjugatedGroup_free Γ P
    ∀ hF : OrbitSurface.area H univ ≠ ⊤,
      (completeBorderedGeometry Γ hf).genus = (completeBorderedGeometry H hF).genus ∧
      (completeBorderedGeometry Γ hf).cusps = (completeBorderedGeometry H hF).cusps := by
  intro H hF
  let : DiscreteTopology H := conjugatedGroup_discrete Γ P
  let : IsCancelSMul H ℍ := conjugatedGroup_free Γ P
  have hArea : OrbitSurface.area H univ = OrbitSurface.area Γ univ :=
    conjugate_orbit_total_area Γ P
  let B := completeBorderedGeometry Γ hf
  let C := completeBorderedGeometry H hF
  have hCusp : B.cusps = C.cusps := Nat.card_congr (conjugate_parabolic_cusp_classes Γ P)
  have hGB : ENNReal.ofReal (2 * Real.pi * (C.negativeEuler : ℝ)) =
      ENNReal.ofReal (2 * Real.pi * (B.negativeEuler : ℝ)) :=
    C.gauss_bonnet.symm.trans (hArea.trans B.gauss_bonnet)
  have hEuler : C.negativeEuler = B.negativeEuler := by
    have h := congrArg ENNReal.toReal hGB
    rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at h
    exact_mod_cast (mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h)
  have hBE := B.euler_eq
  have hCE := C.euler_eq
  have hB₀ : B.boundaries = 0 := completeBorderedGeometry_boundaries_zero Γ hf
  have hC₀ : C.boundaries = 0 := completeBorderedGeometry_boundaries_zero H hF
  have hGenus : B.genus = C.genus := by omega
  exact ⟨hGenus,hCusp⟩

end WP.Geometry.HyperbolicCusps
