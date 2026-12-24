import Papers.WP.Proof.AlgebraicGeometry.ActualPencilDirectionLinear

/-! Linearity of first-order coefficients specified on a moving chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison

open PencilGrad Variation


open WP.AlgebraicGeometry.CurveGenus TrivSqZeroExt
open scoped DualNumber

variable {X Y Z : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of ℂ)}
    {p : Y ⟶ Spec (CommRingCat.of ℂ[ε])} {t : Z ⟶ Spec (CommRingCat.of Two)}
    {j : Y ⟶ X} {k : Z ⟶ X}
    (H : IsPullback j p q (Spec.algebraMap ℂ ℂ[ε]))
    (G : IsPullback k t q (Spec.algebraMap ℂ Two))
    {U : X.Opens} (hU : IsAffineOpen U)

theorem jet_linear (x : Γ(X, U)) (v : Direction → Γ(X, U))
    {W : Z.Opens} (s : Γ(Z, W)) {i : X ⟶ Z} [Surjective i]
    (he : i ≫ k = 𝟙 X) (hW : i ⁻¹ᵁ W = U)
    (h : ∀ L, ∃ h : j ⁻¹ᵁ U ≤ along H G L ⁻¹ᵁ W,
      (along H G L).appLE W (j ⁻¹ᵁ U) h s = jet H hU x (v L))
    (L N : Direction) (c : ℂ) :
    letI : Algebra ℂ Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
    v (L + c • N) = v L + c • v N := by
  have hw : W = k ⁻¹ᵁ U :=
    SetLike.coe_injective (Set.preimage_injective.mpr i.surjective
      (congrArg (fun T : X.Opens => (T : Set X)) (hW.trans (retract_preimage he U).symm)))
  subst W
  have hv (l : Direction) : coefficient H G hU s l = v l := by
    obtain ⟨_, hh⟩ := h l
    exact coefficient_eq H G hU s hh
  rw [← hv, ← hv, ← hv]
  exact coefficient_linear H G hU s L N c

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison
