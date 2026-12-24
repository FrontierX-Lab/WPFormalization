import Papers.WP.Proof.External.Classical.ActualCofinalMixedPositivity

/-! Every regular global function on a proper scheme over a field is a unit.
No integrality or reducedness assumption is imposed on the scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

open WP.Geometry Polynomial

/-- A regular element in an algebraic algebra over a field divides an
invertible scalar, even when the algebra has zero divisors. -/
theorem unit_of_algebraic_regular {R : Type} [CommRing R] [Algebra K R] {x : R}
    (ha : IsAlgebraic K x) (hr : x ∈ nonZeroDivisors R) : IsUnit x := by
  obtain ⟨p, hp, hx⟩ := ha.exists_nonzero_coeff_and_aeval_eq_zero hr
  rw [← Polynomial.X_mul_divX_add p, map_add, map_mul, aeval_X, aeval_C] at hx
  apply isUnit_of_dvd_unit _ ((isUnit_iff_ne_zero.mpr hp).map (algebraMap K R))
  exact ⟨-aeval x p.divX, by rw [mul_neg, eq_neg_of_add_eq_zero_right hx]⟩

/-- An injective endomorphism of the unit module is multiplication by an
invertible global function on every proper scheme over the field. -/
theorem mono_unit_global_isUnit (q : W ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (u : unit W ⟶ unit W) [Mono u] :
    IsUnit (show Γ(W, ⊤) from Scheme.Modules.Hom.app u ⊤ (1 : Γ(W, ⊤))) := by
  let _ := GroundSections.groundAlgebra q
  let _ : Algebra.IsIntegral K Γ(W, ⊤) := by
    have h : (GroundSections.constants q).hom.IsIntegral := by
      apply RingHom.isIntegral_respectsIso.2
        (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
      exact isIntegral_appTop_of_universallyClosed q
    exact algebraMap_isIntegral_iff.mp h
  let f : Γ(W, ⊤) →ₗ[Γ(W, ⊤)] Γ(W, ⊤) :=
    ((WP.Geometry.SectionConormal.sections (⊤ : W.Opens)).map u).hom
  have hf : Function.Injective f := (ModuleCat.mono_iff_injective _).mp
    ((WP.Geometry.SectionConormal.sections (⊤ : W.Opens)).map_mono u)
  change IsUnit (f 1)
  apply unit_of_algebraic_regular ((Algebra.IsIntegral.isIntegral (R := K) _).isAlgebraic)
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  apply hf
  rw [map_zero, ← mul_one x, ← smul_eq_mul, map_smul, smul_eq_mul]
  exact hx

end WP.NefFoundations
