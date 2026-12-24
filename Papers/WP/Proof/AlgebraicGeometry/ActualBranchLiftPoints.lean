import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTwoPrimes

/-! A closed point above a rational point of the conductor over an algebraically closed field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {K B C : Type} [Field K] [IsAlgClosed K]
    [CommRing B] [CommRing C] [Algebra K B] [Algebra K C] (i : B →ₐ[K] C)

theorem point_of_prime (hi : i.toRingHom.IsIntegral) (v : B →ₐ[K] K)
    (P : Ideal C) [P.IsPrime] (h : P.comap i.toRingHom = RingHom.ker v.toRingHom) :
    ∃ w : C →ₐ[K] K, RingHom.ker w.toRingHom = P ∧ ∀ b, w (i b) = v b := by
  let _ := i.toRingHom.toAlgebra
  have : Algebra.IsIntegral B C := ⟨hi⟩
  have hP : P.IsMaximal := by
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := B)
    change (P.comap i.toRingHom).IsMaximal
    rw [h]
    exact RingHom.ker_isMaximal_of_surjective _ (fun x => ⟨algebraMap K B x, v.commutes x⟩)
  let _ := Ideal.Quotient.field P
  let f := Ideal.Quotient.mkₐ K P
  have hf (b : B) : f (i b) = algebraMap K (C ⧸ P) (v b) := by
    have hb : b - algebraMap K B (v b) ∈ P.comap i.toRingHom := by
      rw [h]
      change v _ = 0
      rw [map_sub, v.commutes]
      exact sub_self _
    have he : f (i (b - algebraMap K B (v b))) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
    rwa [map_sub, i.commutes, map_sub, f.commutes, sub_eq_zero] at he
  have hI : Algebra.IsIntegral K (C ⧸ P) := by
    constructor
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective K P z
    exact _root_.IsIntegral.map_of_comp_eq v.toRingHom f.toRingHom
      (RingHom.ext fun b => (hf b).symm) (Algebra.IsIntegral.isIntegral (R := B) x)
  let g : (C ⧸ P) →ₐ[K] K := IsAlgClosed.lift
  refine ⟨g.comp f, ?_, fun b => ?_⟩
  · ext z
    change g (f z) = 0 ↔ z ∈ P
    rw [map_eq_zero_iff g g.injective]
    exact Ideal.Quotient.eq_zero_iff_mem
  · change g (f (i b)) = v b
    rw [hf, g.commutes]
    rfl

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
