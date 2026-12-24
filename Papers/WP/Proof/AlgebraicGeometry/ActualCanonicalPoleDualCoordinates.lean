import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalSimplePoleIdealDual
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualPolePresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualProjectiveEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenComparisonGluing

/-! The two generating line quotients on the original marked family.
These are defined on whole opens, with no affineness hypothesis off the mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves.ActualMarkSimplePole

variable {S X Y : Scheme.{0}} {σ : S ⟶ X} [IsClosedImmersion σ]
    (c : X ⟶ Y) (B : Y.affineOpens) (s : ActualMarkSimplePole σ (c ⁻¹ᵁ B.val))

private abbrev A := Γ(Y,B.val)
private abbrev J := (σ ≫ c).ker.ideal B
private abbrev M := Module.Dual (A B) (J (σ := σ) c B)
private abbrev V := (c ⁻¹ᵁ B.val) ⊓ actualSectionComplement σ
private abbrev coef := idealDualCoefficientInclusion (J (σ := σ) c B)

/-- Projective coordinates induced by the whole ideal dual, with the normalized
pole on one generator and the original coefficient on the other. -/
structure DualCoordinates where
  τ : M (σ := σ) c B
  e : IdealDualCoefficientCokernel (J (σ := σ) c B) ≃ₗ[A B ⧸ J (σ := σ) c B]
    A B ⧸ J (σ := σ) c B
  unit : IsUnit (e (idealDualCanonicalQuotient (J (σ := σ) c B) τ))
  chart : M (σ := σ) c B →ₛₗ[onChart c B s] Γ(X,s.U.val)
  off : M (σ := σ) c B →ₛₗ[offMark (σ := σ) c B] Γ(X,V (σ := σ) c B)
  chart_coeff : ∀ r, chart (coef (σ := σ) c B r) = onChart c B s r * s.t
  chart_pole : chart τ = 1 + s.t * s.a
  off_coeff : ∀ r, off (coef (σ := σ) c B r) = offMark (σ := σ) c B r
  off_pole : off τ = s.f

/-- The two actual regular evaluation identities suffice to produce both
line quotients on the original family. -/
theorem dualCoordinates_exists (τ : M (σ := σ) c B)
    (e : IdealDualCoefficientCokernel (J (σ := σ) c B) ≃ₗ[A B ⧸ J (σ := σ) c B]
      A B ⧸ J (σ := σ) c B)
    (hu : IsUnit (e (idealDualCanonicalQuotient (J (σ := σ) c B) τ)))
    (hi : Function.Injective (coef (σ := σ) c B))
    (h₁ : ∀ x, s.t * onChart c B s (τ x) = onChart c B s x.val * (1 + s.t * s.a))
    (h₂ : ∀ x, offMark (σ := σ) c B (τ x) = offMark (σ := σ) c B x.val * s.f) :
    Nonempty (DualCoordinates c B s) := by
  obtain ⟨l,hl,hl'⟩ := actualIdealDualPole_exists_semilinear _ τ e hu hi
    (onChart c B s) s.t (1 + s.t * s.a) (fun x => (mul_comm _ _).trans (h₁ x))
  obtain ⟨k,hk,hk'⟩ := actualIdealDualPole_exists_semilinear _ τ e hu hi
    (offMark (σ := σ) c B) 1 s.f (fun x => (mul_one _).trans (h₂ x))
  exact ⟨τ,e,hu,l,k,hl,hl',fun r => (hk r).trans (mul_one _),hk'⟩

namespace DualCoordinates

variable {c B s} (P : DualCoordinates c B s)

/-- On the pole chart the image generates the unit ideal since its
two values are the parameter and one plus a multiple of the parameter. -/
theorem chart_span : Submodule.span Γ(X,s.U.val) (Set.range P.chart) = ⊤ := by
  let R := Γ(X,s.U.val)
  let L := Submodule.span R (Set.range P.chart)
  have h : s.t ∈ L := by
    have ha : P.chart (coef (σ := σ) c B 1) ∈ L := Submodule.subset_span ⟨_,rfl⟩
    rwa [P.chart_coeff, map_one, one_mul] at ha
  have h' : 1 + s.t * s.a ∈ L := P.chart_pole ▸ Submodule.subset_span ⟨P.τ,rfl⟩
  have hu := L.sub_mem h' (L.smul_mem s.a h)
  rw [smul_eq_mul, mul_comm s.a, add_sub_cancel_right] at hu
  apply top_unique
  intro x _
  simpa only [smul_eq_mul, mul_one] using L.smul_mem x hu

/-- On the complement the coefficient itself maps to one. -/
theorem off_span :
    Submodule.span Γ(X,V (σ := σ) c B) (Set.range P.off) = ⊤ := by
  apply actualEvaluation_span_of_unit _ P.off (coef (σ := σ) c B 1)
  rw [P.off_coeff,map_one]
  exact isUnit_one

/-- A general functional has the corresponding two decompositions. -/
theorem values (η : M (σ := σ) c B) :
    ∃ r u : A B,
      P.chart η = onChart c B s r * s.t + onChart c B s u * (1 + s.t * s.a) ∧
      P.off η = offMark (σ := σ) c B r + offMark (σ := σ) c B u * s.f := by
  obtain ⟨r,u,rfl⟩ := actualIdealDual_generated_by_pole _ P.τ P.e P.unit η
  exact ⟨r,u,by rw [map_add, map_smulₛₗ, P.chart_coeff, P.chart_pole, smul_eq_mul],
    by rw [map_add, map_smulₛₗ, P.off_coeff, P.off_pole, smul_eq_mul]⟩

end DualCoordinates

end WP.AlgebraicGeometry.MarkedCurves.ActualMarkSimplePole
