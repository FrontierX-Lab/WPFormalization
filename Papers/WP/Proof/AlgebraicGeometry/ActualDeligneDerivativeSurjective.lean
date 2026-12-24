import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneDerivativeDescent

/-! The actual adjunction map generates on each smooth affine neighbourhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.SectionConormal
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
open TensorProduct KaehlerDifferential Opposite
open scoped TensorProduct

namespace Adjunction

variable {R : Type} [CommRing R] {X : Scheme.{0}} [X.IsSeparated]
    {p : X ⟶ Spec (CommRingCat.of R)}
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
    (σ : Spec (CommRingCat.of R) ⟶ X) [IsClosedImmersion σ]

local notation "M" => actualCanonicalModuleAtlasLine F
local notation "N" => Functor.obj (Scheme.Modules.pullback σ) (M)
local notation "η" => CategoryTheory.Adjunction.homEquiv
  (Scheme.Modules.pullbackPushforwardAdjunction σ) (M) (N) (𝟙 _)

omit [X.IsSeparated] in
private theorem tower (hσ : σ ≫ p = 𝟙 _) {U : X.Opens} (hU : IsAffineOpen U) :
    letI := actualAffineMapAlgebra (hU.fromSpec ≫ p)
    letI := actualAffineMapAlgebra (hU.preimage σ).fromSpec
    letI := (σ.app U).hom.toAlgebra
    IsScalarTower R Γ(X,U) Γ(Spec (CommRingCat.of R), σ ⁻¹ᵁ U) := by
  let := actualAffineMapAlgebra (hU.fromSpec ≫ p)
  let := actualAffineMapAlgebra (hU.preimage σ).fromSpec
  let := (σ.app U).hom.toAlgebra
  have he : Spec.map (σ.app U) ≫ hU.fromSpec = (hU.preimage σ).fromSpec ≫ σ := by
    rw [σ.app_eq_appLE]
    exact hU.SpecMap_appLE_fromSpec σ _ le_rfl
  apply IsScalarTower.of_algebraMap_eq'
  have ht := Spec.preimage_comp (Spec.map (σ.app U)) (hU.fromSpec ≫ p)
  rw [← Category.assoc, he, Category.assoc, hσ, Category.comp_id, Spec.preimage_map] at ht
  exact congrArg CommRingCat.Hom.hom ht

set_option maxHeartbeats 1150000 in
-- The original affine differential and the two actual section rings carry this scalar tower.
theorem onIdeal_surjective [(M).IsQuasicoherent] (hσ : σ ≫ p = 𝟙 _)
    {x : X} {U : X.Opens} (hU : IsAffineOpen U) (hx : U ≤ (F x).originalOpen)
    (hs : Smooth (hU.fromSpec ≫ p)) : Function.Surjective (onIdeal F σ hU hx) := by
  let k := hU.fromSpec ≫ p
  let := actualAffineMapAlgebra k
  let := actualAffineMapAlgebra (hU.preimage σ).fromSpec
  let := (σ.app U).hom.toAlgebra
  let := tower σ hσ hU
  let A := Γ(X, U)
  let B := Γ(Spec (CommRingCat.of R), σ ⁻¹ᵁ U)
  let : Algebra.Etale R B := actualAffineMapAlgebra_etale (hU.preimage σ).fromSpec
  let : Algebra.Smooth R A :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp
      (show Smooth (Spec.map (CommRingCat.ofHom (algebraMap R A))) from
        (actualAffineMapAlgebra_SpecMap k).symm ▸ hs))
  let E := actualCanonicalModuleAtlasLine_affineSectionEquiv F hU hx
  have hd : Function.Surjective (derivative F hU hx) :=
    E.symm.surjective.comp (fundamental_surjective ((F x).overlapCanonicalLine hU hx))
  intro z
  obtain ⟨m, hm⟩ :=
    actualAffineClosedImmersion_moduleSection_surjective σ hU (M) (N) (𝟙 _) z
  obtain ⟨a, ha, he⟩ := from_ideal (R := R) (A := A) (B := B)
    (σ.app_surjective U hU) _ (derivative F hU hx) hd m
  have hr : a ∈ Set.range ((inclusion σ).app U) := by
    rw [inclusion_range σ ⟨U, hU⟩]
    change a ∈ σ.ker.ideal ⟨U, hU⟩
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
    exact ha
  obtain ⟨t, ht⟩ := hr
  refine ⟨t, ?_⟩
  rw [onIdeal_apply, ht]
  let T := actualAffineOpenModuleTensorEquiv σ hU (hU.preimage σ) (M) (N) (𝟙 _)
  have hT := actualAffineOpenModuleTensorEquiv_one_tmul σ hU (hU.preimage σ) (M) (N) (𝟙 _)
  exact (hT (derivative F hU hx (D R A a))).symm.trans
    ((congrArg T he).trans ((hT m).trans hm))

end Adjunction

end WP.AlgebraicGeometry.MarkedCurves.Deligne
