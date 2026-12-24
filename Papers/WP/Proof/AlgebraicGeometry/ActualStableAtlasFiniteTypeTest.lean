import Papers.WP.Proof.AlgebraicGeometry.ActualStableAtlasLocalTest
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFiniteTypeTests

/-! Étale atlases on stable marked curves are detected by finite type affine tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

open WP.Geometry.Prestable

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g n : ℕ} {ι : Type} {T S : Scheme.{0}} (Y : ι → M g n)
    (q : T ⟶ U) (G : StableMarkedCurveFamily T g n)

/-- The proposed atlas is tested only on finitely generated complex algebras. -/
def FiniteTypeAtlasTests : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    (D : StableMarkedCurveFamily (Spec (CommRingCat.of B)) g n),
    AtlasAt Y (Spec.algebraMap ℂ B) D

/-- No regularity or reducedness condition on the complex algebra is needed. -/
theorem atlasAt_spec_of_finiteType [∀ i, LocallyOfFinitePresentation (Y i).ground]
    (hr : 2 < 2 * g + n) (h : FiniteTypeAtlasTests Y)
    (R : Type) [CommRing R] (r : Spec (CommRingCat.of R) ⟶ U)
    (D : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) :
    AtlasAt Y r D := by
  let _ := actualAffineMapAlgebra r
  obtain ⟨B, _, _, _, L, f, hf, ⟨a⟩⟩ := exists_actualStableFiniteTypeTest R D hr
  have hv := ((h B L).pull f hr).transport (H := D) (inv a)
  rw [hf, show Spec.algebraMap ℂ R = r from actualAffineMapAlgebra_SpecMap r] at hv
  exact hv

theorem atlasAt_of_finiteType [∀ i, LocallyOfFinitePresentation (Y i).ground]
    (hr : 2 < 2 * g + n) (h : FiniteTypeAtlasTests Y) :
    AtlasAt Y q G := by
  apply atlasAt_of_affine Y q G hr
  intro i
  exact atlasAt_spec_of_finiteType Y hr h Γ(T, i.val) _ _

/-- For locally finitely presented charts the finite type test, the
locally Noetherian atlas and the atlas on arbitrary scheme tests agree. -/
theorem chartAtlas_iff_finiteType [∀ i, LocallyOfFinitePresentation (Y i).ground]
    (hr : 2 < 2 * g + n) : chartAtlas Y ↔ FiniteTypeAtlasTests Y := by
  constructor
  · intro h B _ _ _ D
    let _ := Algebra.FiniteType.isNoetherianRing ℂ B
    exact h ⟨_, inferInstance, Spec.algebraMap ℂ B, D⟩
  · intro h D
    exact atlasAt_of_finiteType Y D.ground D.family hr h

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
