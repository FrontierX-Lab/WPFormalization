import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalNodalCommonMarkedAffineAtClosedFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualCommonNodalCanonicalMarkSmooth

/-! The original canonical mark is smooth at every original nodal closed-fibre marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [X.IsSeparated]
  (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] (σ : Y ⟶ X) [IsClosedImmersion σ]
  (hσ : σ ≫ f = 𝟙 Y) (U : X.affineOpens) (hU : U.val ≤ f ⁻¹ᵁ (σ ⁻¹ᵁ U.val))

private abbrev W := σ ⁻¹ᵁ U.val
private abbrev A := Γ(X, U.val)
private abbrev R := Γ(Y, W σ U)
private abbrev hW := U.property.preimage σ
private abbrev fU := Spec.map (f.appLE (W σ U) U.val hU)
private abbrev σU := Spec.map (σ.app U.val)
private abbrev q := actualIdealDualRelativeProj_toBase σ.ker ≫ f
private abbrev I := σ.ker.ideal U

include hσ in
/-- The actual original nodal closed-fibre marking lifts to the smooth locus
of the actual global ideal-dual expansion. -/
theorem actualOriginalNodalCanonicalMark_mem_smoothLocus
    [LocallyOfFinitePresentation (q f σ)] (mark : Y ⟶ actualIdealDualRelativeProj σ.ker)
    (e : IdealDualCoefficientCokernel (I σ U) ≃ₗ[A U ⧸ I σ U] A U ⧸ I σ U)
    (hMark : (W σ U).ι ≫ mark =
      actualClosedMarkToAffineProj σ U e ≫ colimit.ι (actualAffineIdealDualProjDiagram σ.ker) U)
    (m : Ideal (R σ U)) [m.IsMaximal] :
    let K := R σ U ⧸ m
    letI : Field K := Ideal.Quotient.field m
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
    let s : Spec (R σ U) := ⟨m, inferInstance⟩
    ∀ (x : ↥(pullback i (fU f σ U hU))), NodeNeighbourhood (pullback.fst i (fU f σ U hU)) x →
      pullback.snd i (fU f σ U hU) x = σU σ U s →
      mark ((hW σ U).fromSpec s) ∈ (q f σ).smoothLocus := by
  intro K i s x hxNode hx
  obtain ⟨B, _, ρ, t, T, _, _, u, w, α, β, δ, hρ, ht, hα, hβ, hGround, hRead, hJ, hDelta, hKer⟩ :=
    actualOriginalNodalCommonMarkedAffineAtClosedFibre f σ hσ U hU m x hxNode hx
  let : IsNoetherianRing (R σ U) := IsLocallyNoetherian.component_noetherian ⟨W σ U, hW σ U⟩
  let : Algebra (R σ U) B := ρ.toAlgebra
  let : Algebra.Etale (R σ U) B := hρ
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing (R σ U) B
  have hm := actualCommonNodalCanonicalMark_mem_smoothLocus f σ U hU mark e hMark
    u w ρ hρ α hα β hβ δ hGround hRead hJ hDelta hKer t
  change mark ((hW σ U).fromSpec ((Spec.map (CommRingCat.ofHom ρ)) t)) ∈ (q f σ).smoothLocus at hm
  rwa [ht] at hm

end WP.AlgebraicGeometry.MarkedCurves
