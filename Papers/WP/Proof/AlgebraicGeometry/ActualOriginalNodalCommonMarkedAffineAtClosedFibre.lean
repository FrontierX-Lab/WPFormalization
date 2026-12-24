import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalNodalProjFlatAt

/-! Actual marked affine étale comparisons at the original closed-fibre node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

attribute [local instance] actualNodalProjLocalRing

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] (σ : Y ⟶ X) [IsClosedImmersion σ]
  (hσ : σ ≫ f = 𝟙 Y) (U : X.affineOpens) (hU : U.val ≤ f ⁻¹ᵁ (σ ⁻¹ᵁ U.val))

private abbrev W := σ ⁻¹ᵁ U.val
private abbrev A := Γ(X, U.val)
private abbrev R := Γ(Y, W σ U)
private abbrev hW := U.property.preimage σ
private abbrev fU := Spec.map (f.appLE (W σ U) U.val hU)
private abbrev σU := Spec.map (σ.app U.val)

include hσ in
/-- A nodal point on the original marking admits one affine comparison
which retains both actual augmentations and the common marking ideal. -/
theorem actualOriginalNodalCommonMarkedAffineAtClosedFibre
    (m : Ideal (R σ U)) [m.IsMaximal] :
    let K := R σ U ⧸ m
    letI : Field K := Ideal.Quotient.field m
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
    let s : Spec (R σ U) := ⟨m, inferInstance⟩
    ∀ (x : ↥(pullback i (fU f σ U hU))), NodeNeighbourhood (pullback.fst i (fU f σ U hU)) x →
      pullback.snd i (fU f σ U hU) x = σU σ U s →
      ∃ (D : Type) (_ : CommRing D) (ρ : R σ U →+* D) (t : Spec (.of D))
        (T : Type) (_ : CommRing T) (_ : Algebra D T) (a b : D)
        (α : A U →+* T) (β : OriginalRing a b →ₐ[D] T) (δ : T →ₐ[D] D),
        ρ.Etale ∧ Spec.map (CommRingCat.ofHom ρ) t = s ∧
        α.Etale ∧ β.toRingHom.Etale ∧
        α.comp (f.appLE (W σ U) U.val hU).hom = (algebraMap D T).comp ρ ∧
        δ.toRingHom.comp α = ρ.comp (σ.app U.val).hom ∧
        (σ.ker.ideal U).map α = (MarkedNodeIdeal a b).map β.toRingHom ∧
        δ.comp β = originalMark a b ∧
        RingHom.ker δ.toRingHom = (MarkedNodeIdeal a b).map β.toRingHom := by
  intro K i s x hxNode hx
  let : Field K := Ideal.Quotient.field m
  let : IsNoetherianRing (R σ U) := IsLocallyNoetherian.component_noetherian ⟨W σ U, hW σ U⟩
  let : IsNoetherianRing (A U) := IsLocallyNoetherian.component_noetherian U
  let : Flat (fU f σ U hU) := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
    (f.flat_appLE (hW σ U) U.property hU)
  let : LocallyOfFiniteType (fU f σ U hU) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (f.finiteType_appLE (hW σ U) U.property hU)
  let : Algebra (R σ U) (A U) := actualAffineSectionAlgebra f σ U hU
  let ε := actualAffineSectionAugmentation f σ U hU hσ
  have hσU : σU σ U ≫ fU f σ U hU = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom ε.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (R σ U) (A U))) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext ε.commutes))
  obtain ⟨B, v, t, hv, ht, Z, l, τ, u, w, n, hl, hn, hBase, hMark, hOrig⟩ :=
    actualRelativeMarkedStandardNodeChart_of_closedFibreNode (fU f σ U hU) (σU σ U) hσU m x hxNode s hx
  let : Etale v := hv
  let : Etale l := hl
  let : Etale n := hn
  obtain ⟨D, C, ρ, γ, t', hρ, ht', a, b, r, j, k, hj, hk, hLeft, hRight⟩ :=
    actualAffineRelativeMarkedNodeRingChart_exists ε v t l τ u w n hBase hMark hOrig
  let : Algebra (R σ U) D := ρ.toAlgebra
  let : Algebra D C := γ.toAlgebra
  let : Algebra.Etale (R σ U) D := hρ
  let H := D ⊗[R σ U] A U
  let : IsNoetherianRing (A U ⊗[R σ U] D) := Algebra.FiniteType.isNoetherianRing (A U) _
  let : IsNoetherianRing H := isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm _ _ _).toRingEquiv
  let : Algebra H C := j.toRingHom.toAlgebra
  let : Algebra.Etale H C := hj
  let : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing H C
  obtain ⟨T, _, _, α, β, δ, _, hα, hβ, hGround, hDelta, hIdeal, hRightRead, hKer⟩ :=
    actualCommonNodalAffineMarkedChart_exists ε a b r j k hj hk hLeft hRight
  have hI : (σ.ker.ideal U).map α = (MarkedNodeIdeal a b).map β.toRingHom := by
    rw [← actualAffineSectionAugmentation_ker f σ U hU hσ]
    exact hIdeal
  exact ⟨D, _, ρ, t', T, _, _, a, b, α, β, δ, hρ, ht'.trans ht,
    hα hρ, hβ, hGround, hDelta, hI, hRightRead, hKer⟩

end WP.AlgebraicGeometry.MarkedCurves
