import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalFrame

/-! Change of coordinates on the literal projective line used to normalize the curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre WP.Geometry.Prestable
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.ComponentStability WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.NonzeroProjectiveLine
variable {n : ℕ} (hr : 2 < 2 * 0 + n) (C : StableMarkedCurveFamily G₀ 0 n)
variable [Smooth C.prestable.projection]

namespace Sphere


private theorem evaluation (z : ℂˣ) (b : Bool) :
    (LaurentPolynomial.eval₂ (RingHom.id ℂ) z).comp (lineLaurentPolynomial ℂ b) =
      (Polynomial.aeval (if b then (z : ℂ) else (z⁻¹ : ℂˣ).val)).toRingHom := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    change LaurentPolynomial.eval₂ _ z (Polynomial.aeval _ (Polynomial.C a)) =
      Polynomial.aeval _ (Polynomial.C a)
    rw [Polynomial.aeval_C, Polynomial.aeval_C]
    exact LaurentPolynomial.eval₂_C _ _ _
  · change LaurentPolynomial.eval₂ _ z (Polynomial.aeval _ Polynomial.X) =
      Polynomial.aeval _ Polynomial.X
    rw [Polynomial.aeval_X, Polynomial.aeval_X]
    cases b <;> simp [LaurentPolynomial.eval₂_T]

theorem reciprocal {z : ℂ} (hz : z ≠ 0) : loc hr C true z⁻¹ = loc hr C false z := by
  let u := (Units.mk0 z hz)⁻¹
  have h := congrArg (Spec.map (CommRingCat.ofHom
    (LaurentPolynomial.eval₂ (RingHom.id ℂ) u)) ≫ ·) (lineLaurent_square ℂ)
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, evaluation, evaluation] at h
  apply Surface.ext
  apply (cancel_mono (frame hr C).iso.hom).mp
  rw [loc_apply, loc_apply]
  simpa only [u, inv_inv, Bool.false_eq_true, ↓reduceIte, Units.val_mk0,
    Units.val_inv_eq_inv_val, ev] using h.symm

theorem loc_zero : loc hr C false 0 = marked hr (three hr 0) :=
  Surface.ext ((frame hr C).symm.marks 0)

theorem loc_one : loc hr C false 1 = marked hr (three hr 1) :=
  Surface.ext ((frame hr C).symm.marks 1)

theorem loc_infty : loc hr C true 0 = marked hr (three hr 2) :=
  Surface.ext ((frame hr C).symm.marks 2)

theorem cover (x : Surface hr C) : (∃ z, x = loc hr C false z) ∨ x = loc hr C true 0 := by
  have e : (x.point ≫ (frame hr C).iso.hom) ≫ lineStructureMorphism ℂ = 𝟙 _ := by
    rw [Category.assoc, (frame hr C).hom_over, x.ground]
  rcases fieldPoint_eq_affine_or_infinity ℂ _ e with ⟨z, hz⟩ | h
  · left
    refine ⟨z, Surface.ext ((cancel_mono (frame hr C).iso.hom).mp ?_)⟩
    rw [loc_apply]
    exact hz
  · right
    apply Surface.ext
    apply (cancel_mono (frame hr C).iso.hom).mp
    rw [loc_apply]
    exact h

theorem loc_ne (z : ℂ) : loc hr C false z ≠ loc hr C true 0 := by
  intro e
  have h := congrArg (fun x : Surface hr C => x.point ≫ (frame hr C).iso.hom) e
  simp only [loc_apply] at h
  change affinePoint ℂ z = infinityPoint ℂ at h
  have hd := affine_infinity_disjoint ℂ z
  rw [h] at hd
  obtain ⟨x, hx⟩ := Set.range_nonempty (infinityPoint ℂ)
  exact Set.disjoint_left.mp hd hx hx

end Sphere

end Surface

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
