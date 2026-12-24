import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNodeNormalization

/-! Affine neighbourhoods with finite normalization in all finite field extensions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


theorem FiniteNormalization.equiv {A B : Type} [CommRing A] [CommRing B] [IsDomain A]
    (h : FiniteNormalization A) (e : A ≃+* B) : FiniteNormalization B := by
  let : IsDomain B := Function.Injective.isDomain e.symm e.symm.injective
  let : Algebra A B := e.toRingHom.toAlgebra
  let : Module.Finite A B := RingHom.Finite.of_surjective e.toRingHom e.surjective
  exact h.finite e.injective

variable {X Y : Scheme.{0}}

def NormalizationBasis (x : X) : Prop :=
  ∀ U : X.Opens, x ∈ U → ∃ W : X.Opens,
    x ∈ W ∧ W ≤ U ∧ IsAffineOpen W ∧ IsDomain Γ(X, W) ∧ FiniteNormalization Γ(X, W)

theorem normalization_spec {A : Type} [CommRing A] [IsDomain A] (h : FiniteNormalization A)
    (x : Spec (CommRingCat.of A)) : NormalizationBasis x := by
  let T := Spec (CommRingCat.of A)
  let e : A ≃+* Γ(T, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv
  let : IsDomain Γ(T, ⊤) := Function.Injective.isDomain e.symm e.symm.injective
  intro U hx
  obtain ⟨f, hf, hx'⟩ := (isAffineOpen_top T).exists_basicOpen_le ⟨x, hx⟩ trivial
  have hn : f ≠ 0 := by
    rintro rfl
    simp at hx'
  have hs := powers_le_nonZeroDivisors_of_noZeroDivisors hn
  let : IsLocalization.Away f Γ(T, T.basicOpen f) :=
    (isAffineOpen_top T).isLocalization_basicOpen f
  exact ⟨_, hx', hf, (isAffineOpen_top T).basicOpen f,
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hs, (h.equiv e).localization _ hs _⟩

theorem NormalizationBasis.forward (j : X ⟶ Y) [IsOpenImmersion j] (x : X)
    (h : NormalizationBasis x) : NormalizationBasis (j x) := by
  intro U hx
  obtain ⟨W, hw, hl, ha, _, hn⟩ := h (j ⁻¹ᵁ U) hx
  let e := (j.appIso W).symm.commRingCatIsoToRingEquiv
  refine ⟨j ''ᵁ W, ⟨x, hw, rfl⟩, ?_, ha.image_of_isOpenImmersion j,
    Function.Injective.isDomain e.symm e.symm.injective, hn.equiv e⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hl hy

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
