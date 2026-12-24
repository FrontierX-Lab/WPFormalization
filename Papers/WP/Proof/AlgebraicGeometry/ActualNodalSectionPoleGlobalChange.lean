import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedDualProjGlobalMark

/-! Relative ideal-dual Proj with its actual marking commutes with local
ground change when the original pole is detected on the residue fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev Line {D : Scheme.{0}} {E : Scheme.{0}} (a : D ⟶ E) (U : E.affineOpens) :=
  IdealDualCoefficientCokernel (a.ker.ideal U) ≃ₗ[Γ(E, U.val) ⧸ a.ker.ideal U]
    Γ(E, U.val) ⧸ a.ker.ideal U

/-- A Cartesian change of the actual relative projection, preserving every
choice of the affine quotient markings used for its canonical section. -/
structure ActualMarkedDualGroundChange {S T X Y : Scheme.{0}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (σ : S ⟶ X) [IsClosedImmersion σ] (t : T ⟶ Y) [IsClosedImmersion t]
    (g : Y ⟶ X) (k : T ⟶ S) where
  hom : actualIdealDualRelativeProj t.ker ⟶ actualIdealDualRelativeProj σ.ker
  square : IsPullback hom (actualIdealDualRelativeProj_toBase t.ker)
    (actualIdealDualRelativeProj_toBase σ.ker) g
  marked : ∀ {M N : Type} (U : M → X.affineOpens) (hU : ∀ x : S, ∃ i, σ x ∈ (U i).val)
    (E : ∀ i, Line σ (U i)) (V : N → Y.affineOpens) (hV : ∀ y : T, ∃ i, t y ∈ (V i).val)
    (F : ∀ i, Line t (V i)),
    actualClosedMarkGlobalLift t V hV F ≫ hom = k ≫ actualClosedMarkGlobalLift σ U hU E

variable {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] {Z : Type} [CommRing Z]
variable [IsNoetherianRing S] {X Y : Scheme.{0}} [IsLocallyNoetherian Y]
    {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of S)}
    [IsProper p] [Flat p] [GeometricallyReduced p] [GeometricallyConnected p]
    {g : Y ⟶ X} (H : IsPullback g p q (Spec.algebraMap R S))
    (σ : Spec (CommRingCat.of R) ⟶ X) [IsClosedImmersion σ]
    (t : Spec (CommRingCat.of S) ⟶ Y) [IsClosedImmersion t]
    (B : X.affineOpens)

private abbrev I := σ.ker.ideal B
private abbrev A := Γ(X, B.val)

variable [IsLocallyNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))]
    [IsAffineHom (pullback.diagonal (terminal.from Y))]

include H

set_option maxHeartbeats 2700000 in
-- Glue the actual marked affine comparison, including the contracted section, over the whole family.
/-- Global marked Cartesian change for a nodal projection over a local ring.
All pole and non-scalarity input is on the original scheme. -/
theorem actualNodalSectionPole_globalChange
    (hσ : σ ≫ q = 𝟙 _) (ht : t ≫ p = 𝟙 _) (hgt : t ≫ g = Spec.algebraMap R S ≫ σ)
    (hNodal : HasActualNodalFieldFibres p) (hB : σ ⁻¹ᵁ B.val = ⊤)
    (τ : Module.Dual (A B) (I σ B)) (e : Line σ B)
    (hu : IsUnit (e (idealDualCanonicalQuotient (I σ B) τ)))
    (π : A B →+* Z) (hπ : ∀ r : R, ¬ IsUnit r → π (affineGroundConstants q B.val r) = 0)
    (hτ : ∀ r : A B, ∃ x : I σ B, π (τ x - r * x.val) ≠ 0) :
    Nonempty (ActualMarkedDualGroundChange σ t g (Spec.algebraMap R S)) := by
  let _ : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have hC := B.property.preimage g
  obtain ⟨P⟩ := actualNodalSectionPole_chartChange H σ t B hσ ht hgt hNodal hB hC
    τ e hu π hπ hτ
  have h : IsPullback (t ≫ p) (Spec.algebraMap R S) (Spec.algebraMap R S) (σ ≫ q) := by
    rw [ht,hσ]
    exact IsPullback.id_horiz _
  have h' := h.of_right hgt H.flip
  obtain ⟨f,hf,hf'⟩ := actualMarkedDualProj_globalChange h' B hB hC P
  have htC : t ⁻¹ᵁ g ⁻¹ᵁ B.val = ⊤ := by
    rw [← Scheme.Hom.comp_preimage, hgt, Scheme.Hom.comp_preimage, hB,
      Scheme.Hom.preimage_top]
  obtain ⟨e'⟩ := actualNodalSection_wholeAffineLine p t ⟨_,hC⟩ ht htC hNodal
  refine ⟨f,hf,?_⟩
  intro M N U hU E V hV F
  exact actualMarkedDualProj_globalChange_mark h' B hB hC P f hf' e e' U hU E V hV F

end WP.AlgebraicGeometry.MarkedCurves
