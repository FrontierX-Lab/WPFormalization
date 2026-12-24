import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionAugmentation
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeMarkedNodeRingChart
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedMarkLineNodeAndSmooth
import Papers.WP.Proof.AlgebraicGeometry.AffineMarkTensorAugmentationKernel

/-! The original marking quotient is a line near the actual pointed nodal chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

local instance actualOriginalClosedMarkNodeRing {B : Type} [CommRing B] (x y : B) : CommRing (OriginalRing x y) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (x * y)))

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  (f : X ⟶ Y) (σ : Y ⟶ X) [IsClosedImmersion σ]
  (hσ : σ ≫ f = 𝟙 Y) (U : X.affineOpens) (hU : U.val ≤ f ⁻¹ᵁ (σ ⁻¹ᵁ U.val))

private abbrev W := σ ⁻¹ᵁ U.val
private abbrev A := Γ(X, U.val)
private abbrev R := Γ(Y, W σ U)
private abbrev I := σ.ker.ideal U
private abbrev hW := U.property.preimage σ
private abbrev fU := Spec.map (f.appLE (W σ U) U.val hU)
private abbrev σU := Spec.map (σ.app U.val)

include hσ in
/-- A genuine relative standard nodal diagram at the selected original point
supplies a line on an original affine neighbourhood, with its unchanged marking ideal. -/
theorem actualOriginalClosedMarkLine_ofRelativeNodalChart
    {B : CommRingCat.{0}} (v₀ : Spec B ⟶ Spec (R σ U)) [Etale v₀] (t₀ : Spec B)
    {Z : Scheme.{0}} (l : Z ⟶ pullback (fU f σ U hU) v₀) [Etale l] (τ : Spec B ⟶ Z)
    (u w : B) (n : Z ⟶ Spec (CommRingCat.of (OriginalRing u w))) [Etale n]
    (hBase : l ≫ pullback.snd _ _ = n ≫ relativeAffineNodeProjection (u * w))
    (hMark : τ ≫ n = Spec.map (CommRingCat.ofHom (originalMark u w).toRingHom))
    (hOrig : (τ ≫ l) ≫ pullback.fst _ _ = v₀ ≫ σU σ U) :
    ∃ V : X.affineOpens, V ≤ U ∧ σ ((hW σ U).fromSpec (v₀ t₀)) ∈ V.val ∧
      Nonempty (IdealDualCoefficientCokernel (I σ V) ≃ₗ[A V ⧸ I σ V] A V ⧸ I σ V) := by
  let : Algebra (R σ U) (A U) := actualAffineSectionAlgebra f σ U hU
  let ε := actualAffineSectionAugmentation f σ U hU hσ
  obtain ⟨D, C, ρ, γ, t, hρ, ht, a, b, q, j, k, hj, hk, hLeft, hRight⟩ :=
    actualAffineRelativeMarkedNodeRingChart_exists ε v₀ t₀ l τ u w n hBase hMark hOrig
  let : Algebra (R σ U) D := ρ.toAlgebra
  let : Algebra D C := γ.toAlgebra
  let : Algebra.Etale (R σ U) D := hρ
  let : IsNoetherianRing (R σ U) := IsLocallyNoetherian.component_noetherian ⟨W σ U, hW σ U⟩
  let : IsNoetherianRing (A U) := IsLocallyNoetherian.component_noetherian U
  let : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing (R σ U) D
  let T := D ⊗[R σ U] A U
  let e := Algebra.TensorProduct.includeRight (R := R σ U) (A := D) (B := A U)
  let η := baseChangedAugmentation (T := D) ε
  have he : e.toRingHom.Flat := actualAffineMarkedTensorPullback_flat (R := R σ U) (A := A U) (B := D)
  let : IsNoetherianRing (A U ⊗[R σ U] D) := Algebra.FiniteType.isNoetherianRing (A U) _
  let : IsNoetherianRing T := isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm _ _ _).toRingEquiv
  let : Algebra T C := j.toRingHom.toAlgebra
  let : Algebra.Etale T C := hj
  let : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing T C
  have hI : (I σ U).map e.toRingHom = RingHom.ker η.toRingHom := by
    have hI₀ : RingHom.ker ε.toRingHom = I σ U :=
      actualAffineSectionAugmentation_ker f σ U hU hσ
    exact (congrArg (fun P : Ideal (A U) => P.map e.toRingHom) hI₀.symm).trans
      (affineMarkTensorAugmentation_ker (B := D) ε).symm
  let y := (hW σ U).fromSpec (v₀ t₀)
  have hy : σ y ∈ U.val := by
    have h : y ∈ (W σ U : Set Y) := by
      rw [← (hW σ U).range_fromSpec]
      exact ⟨v₀ t₀, rfl⟩
    exact h
  have hp : U.property.fromSpec (Spec.map (CommRingCat.ofHom (η.toRingHom.comp e.toRingHom)) t) = σ y := by
    have hd : Spec.map (CommRingCat.ofHom (η.toRingHom.comp e.toRingHom)) ≫ U.property.fromSpec =
        Spec.map (CommRingCat.ofHom ρ) ≫ (hW σ U).fromSpec ≫ σ := by
      rw [show CommRingCat.ofHom (η.toRingHom.comp e.toRingHom) =
        CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom η.toRingHom from rfl, Spec.map_comp]
      have hs := affineSection_tensorSquare_comm (T := D) ε
      change Spec.map (CommRingCat.ofHom η.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.toRingHom) = _ at hs
      rw [hs, Category.assoc, actualAffineSectionAugmentation_intoOriginal f σ U hU hσ]
      rfl
    have hd' := congrArg (fun k : Spec D ⟶ X => k t) hd
    change _ = σ ((hW σ U).fromSpec (Spec.map (CommRingCat.ofHom ρ) t)) at hd'
    rw [ht] at hd'
    exact hd'
  exact actualClosedMarkLine_neighbourhoodOfCommonNode σ U e.toRingHom he η q j hj hI hLeft t y hy hp
    a b k hk hRight

end WP.AlgebraicGeometry.MarkedCurves
