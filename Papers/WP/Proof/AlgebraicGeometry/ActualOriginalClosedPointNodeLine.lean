import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalClosedMarkNodeLine
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeMarkedClosedPointChart

/-! Descent of the genuine marking line at a node of the original closed fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] (σ : Y ⟶ X) [IsClosedImmersion σ]
  (hσ : σ ≫ f = 𝟙 Y) (U : X.affineOpens) (hU : U.val ≤ f ⁻¹ᵁ (σ ⁻¹ᵁ U.val))

private abbrev W := σ ⁻¹ᵁ U.val
private abbrev A := Γ(X, U.val)
private abbrev R := Γ(Y, W σ U)
private abbrev I := σ.ker.ideal U
private abbrev hW := U.property.preimage σ
private abbrev fU := Spec.map (f.appLE (W σ U) U.val hU)
private abbrev σU := Spec.map (σ.app U.val)

include hσ in
/-- A genuine nodal chart of the chosen point in the original closed field
fibre gives an affine line neighbourhood on the original curve at its mark. -/
theorem actualOriginalClosedMarkLine_ofClosedFibreNode (m : Ideal (R σ U)) [m.IsMaximal] :
    let K := R σ U ⧸ m
    letI : Field K := Ideal.Quotient.field m
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
    ∀ (x : ↥(pullback i (fU f σ U hU))), NodeNeighbourhood (pullback.fst i (fU f σ U hU)) x →
      ∀ (s : Spec (R σ U)), pullback.snd i (fU f σ U hU) x = σU σ U s →
      ∃ V : X.affineOpens, V ≤ U ∧ σ ((hW σ U).fromSpec s) ∈ V.val ∧
        Nonempty (IdealDualCoefficientCokernel (I σ V) ≃ₗ[A V ⧸ I σ V] A V ⧸ I σ V) := by
  intro K i x c s hx
  let : Field K := Ideal.Quotient.field m
  let : IsNoetherianRing (R σ U) := IsLocallyNoetherian.component_noetherian ⟨W σ U, hW σ U⟩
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
    actualRelativeMarkedStandardNodeChart_of_closedFibreNode (fU f σ U hU) (σU σ U) hσU m x c s hx
  let : Etale v := hv
  let : Etale l := hl
  let : Etale n := hn
  obtain ⟨V, hVU, hV, E⟩ := actualOriginalClosedMarkLine_ofRelativeNodalChart f σ hσ U hU v t l τ u w n
    hBase hMark hOrig
  exact ⟨V, hVU, ht ▸ hV, E⟩

end WP.AlgebraicGeometry.MarkedCurves
