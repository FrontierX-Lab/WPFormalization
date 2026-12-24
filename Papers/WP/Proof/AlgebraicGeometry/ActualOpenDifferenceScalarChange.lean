import Papers.WP.Proof.AlgebraicGeometry.ActualTwoConicProductConnected
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualAcyclicCoverNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ProjectiveLineLaurentSectionSplitting
import Papers.WP.Proof.AlgebraicGeometry.TwoOpenStructureSheafH1Lifting

/-! Vanishing of native first cohomology for a pair of open charts over an affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.ConicContraction

variable {X Y U V D : Scheme.{0}} {R M : Type} [CommRing R] [CommRing M]

/-- Difference splitting on the actual opens of the scheme. -/
def Difference {Z : Scheme.{0}} (A B : Z.Opens) : Prop :=
  ∀ z : Γ(Z, A ⊓ B), ∃ c : Γ(Z, A), ∃ d : Γ(Z, B),
    Z.presheaf.map (homOfLE (inf_le_right : A ⊓ B ≤ B)).op d -
      Z.presheaf.map (homOfLE (inf_le_left : A ⊓ B ≤ A)).op c = z

theorem scalar_restrict (g : Y ⟶ X) (p : Y ⟶ Spec (CommRingCat.of M))
    {A B : X.Opens} (h : B ≤ A) (a : M) (b : Γ(X, A)) :
    Y.presheaf.map (homOfLE ((Opens.map g.base).monotone h)).op
      (affineGroundConstants p (g ⁻¹ᵁ A) a * g.app A b) =
      affineGroundConstants p (g ⁻¹ᵁ B) a * g.app B (X.presheaf.map (homOfLE h).op b) := by
  rw [map_mul]
  have hc := congrArg (fun m : CommRingCat.of M ⟶ Γ(Y, g ⁻¹ᵁ B) => m a)
    (affineGroundConstants_restrict p ((Opens.map g.base).monotone h))
  have hb := congrArg (fun m : Γ(X, A) ⟶ Γ(Y, g ⁻¹ᵁ B) => m b) (g.naturality (homOfLE h).op)
  exact congrArg₂ (· * ·) hc hb.symm

theorem Difference.pull [Algebra R M] {g : Y ⟶ X} {p : Y ⟶ Spec (CommRingCat.of M)}
    {q : X ⟶ Spec (CommRingCat.of R)}
    (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R M))))
    {A B : X.Opens} (ha : IsAffineOpen (A ⊓ B)) (hs : Difference A B) :
    Difference (g ⁻¹ᵁ A) (g ⁻¹ᵁ B) := by
  let : Algebra R Γ(X, A ⊓ B) := (affineGroundConstants q (A ⊓ B)).hom.toAlgebra
  let : Algebra M Γ(Y, g ⁻¹ᵁ (A ⊓ B)) := (affineGroundConstants p (g ⁻¹ᵁ (A ⊓ B))).hom.toAlgebra
  intro z
  obtain ⟨w, rfl⟩ := (affineSectionTensorEquiv H (A ⊓ B) ha).surjective z
  induction w using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨c, d, he⟩ := hx
    obtain ⟨e, f, hf⟩ := hy
    refine ⟨c + e, d + f, ?_⟩
    rw [map_add, map_add, map_add, ← he, ← hf]
    abel
  | tmul a b =>
    obtain ⟨c, d, he⟩ := hs b
    refine ⟨affineGroundConstants p (g ⁻¹ᵁ A) a * g.app A c,
      affineGroundConstants p (g ⁻¹ᵁ B) a * g.app B d, ?_⟩
    rw [affineSectionTensorEquiv_tmul, ← he, map_sub, mul_sub]
    exact congrArg₂ (· - ·) (scalar_restrict g p inf_le_right a d)
      (scalar_restrict g p inf_le_left a c)

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
