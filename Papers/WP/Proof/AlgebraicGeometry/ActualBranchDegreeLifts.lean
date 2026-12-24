import Papers.WP.Proof.AlgebraicGeometry.ActualBranchDegreeChart

/-! The uniform bounds count actual lifts of field-valued points to the source model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {D N : Scheme.{0}} {L : Type} [Field L] [CharZero L]
local notation "ℓ" => Spec (CommRingCat.of L)

set_option maxHeartbeats 1200000 in
-- Restrict both maps to the same affine chart and compare their actual evaluations.
theorem count_lifts (j : N ⟶ D) [IsAffineHom j]
    (U : D.Opens) (hU : IsAffineOpen U) (d : ℕ)
    (h : letI := (j.app U).hom.toAlgebra
         ∀ x : Γ(N, j ⁻¹ᵁ U), ∃ t : Polynomial Γ(D, U),
           t.Monic ∧ t.natDegree ≤ d ∧ Polynomial.aeval x t = 0)
    (y : ℓ ⟶ D) (hy : Set.range y ⊆ U)
    {I : Type} (p : I → (ℓ ⟶ N)) (hp : ∀ i, p i ≫ j = y) (hi : Function.Injective p) :
    Finite I ∧ Nat.card I ≤ d := by
  let W := j ⁻¹ᵁ U
  have hw : IsAffineOpen W := hU.preimage j
  have h₀ : Set.range y ⊆ Set.range hU.fromSpec := hU.range_fromSpec.symm ▸ hy
  have h₁ (i) : Set.range (p i) ⊆ Set.range hw.fromSpec := by
    rw [hw.range_fromSpec]
    rintro _ ⟨z, rfl⟩
    exact hy ⟨z, congrArg (fun u => u z) (hp i).symm⟩
  let s := IsOpenImmersion.lift hU.fromSpec y h₀
  let t (i) := IsOpenImmersion.lift hw.fromSpec (p i) (h₁ i)
  have ht (i) : t i ≫ Spec.map (j.app U) = s := by
    apply (cancel_mono hU.fromSpec).mp
    rw [Category.assoc, j.app_eq_appLE, IsAffineOpen.SpecMap_appLE_fromSpec _ hU hw,
      IsOpenImmersion.lift_fac_assoc, hp, IsOpenImmersion.lift_fac]
  let _ := (j.app U).hom.toAlgebra
  let g := (Spec.preimage s).hom
  let φ (i) := (Spec.preimage (t i)).hom
  have hg (i) : (φ i).comp (j.app U).hom = g := by
    have e := congrArg Spec.preimage (ht i)
    rw [Spec.preimage_comp, Spec.preimage_map] at e
    exact congrArg CommRingCat.Hom.hom e
  have hφ : Function.Injective φ := by
    intro a b hab
    have e : t a = t b := Spec.preimage_injective (CommRingCat.hom_ext hab)
    apply hi
    exact (IsOpenImmersion.lift_fac _ _ (h₁ a)).symm.trans
      ((congrArg (· ≫ hw.fromSpec) e).trans (IsOpenImmersion.lift_fac _ _ (h₁ b)))
  have : Finite I := finite_evaluations d h g φ hg hφ
  exact ⟨this, count_evaluations d h g φ hg hφ⟩


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
