import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshComposite

/-! The retained-to-full map has the exact simple zero of the final Cartier mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open AlgebraicGeometry.Scheme.IdealSheafData
open TopologicalSpace Opposite

open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace Fresh

variable {S : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))

private theorem cancel {A B C E : Type} [CommRing A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup E] [Module A B] [Module A C] [Module A E]
    (s t : A) (hs : IsRightRegular s) (m : B ≃ₗ[A] A) (c : C ≃ₗ[A] A)
    (e : E ≃ₗ[A] A) (i : B → C) (f : C →ₗ[A] E)
    (u v : A) (hu : IsUnit u) (hv : IsUnit v)
    (hi : ∀ a, c (i a) = u * (s * m a))
    (hf : ∀ a, e (f (i a)) = v * (s * t * m a)) :
    ∃ w : A, IsUnit w ∧ ∀ a, e (f a) = w * (t * c a) := by
  obtain ⟨u, rfl⟩ := hu
  refine ⟨(↑(u⁻¹) : A) * v, (u⁻¹).isUnit.mul hv, ?_⟩
  intro a
  have h : i (m.symm (c a)) = ((u : A) * s) • a := by
    apply c.injective
    rw [hi, LinearEquiv.apply_symm_apply, map_smul, smul_eq_mul, mul_assoc]
  have hh := hf (m.symm (c a))
  rw [h, map_smul, map_smul, smul_eq_mul, LinearEquiv.apply_symm_apply] at hh
  apply hs
  calc
    e (f a) * s = (↑(u⁻¹) : A) * ((↑u * s) * e (f a)) := by
      rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_comm]
    _ = _ := by rw [hh]; ring

set_option maxHeartbeats 1200000 in
-- Cancel the retained Cartier factor in the original two logarithmic frames.
theorem coefficient (V : F.prestable.curve.affineOpens)
    (s t : Γ(F.prestable.curve, V.val)) (hs : (previous F h).ideal V = Ideal.span {s})
    (ht : (last F).ker.ideal V = Ideal.span {t})
    (rs : s ∈ nonZeroDivisorsRight Γ(F.prestable.curve,V.val))
    (rt : t ∈ nonZeroDivisorsRight Γ(F.prestable.curve,V.val))
    (M : F.prestable.curve.Modules) (m : Γ(M,V.val) ≃ₗ[Γ(F.prestable.curve,V.val)]
      Γ(F.prestable.curve,V.val))
    (c : Γ(actualStableMarkedLogarithmicTwist (old F h) M,V.val) ≃ₗ[Γ(F.prestable.curve,V.val)]
      Γ(F.prestable.curve,V.val))
    (e : Γ(actualStableMarkedLogarithmicTwist F M,V.val) ≃ₗ[Γ(F.prestable.curve,V.val)]
      Γ(F.prestable.curve,V.val)) :
    ∃ w : Γ(F.prestable.curve,V.val), IsUnit w ∧ ∀ a,
      e ((add F h M).app V.val a) = w * (t * c a) := by
  obtain ⟨u, hu, hi⟩ := actualLogarithmicInclusion_coefficient (old F h) V s hs rs M m c
  obtain ⟨v, hv, hf⟩ := actualLogarithmicInclusion_coefficient F V (s * t)
    (equation F h V s t hs ht) (mul_mem rs rt) M m e
  rw [← inclusion_add F h] at hf
  exact cancel s t (isRightRegular_iff_mem_nonZeroDivisorsRight.mpr rs) m c e
    ((actualStableMarkedLogarithmicTwist_inclusion (old F h) M).app V.val)
    ((add F h M).val.app (op V.val)).hom u v hu hv hi hf

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
