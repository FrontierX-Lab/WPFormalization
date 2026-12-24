import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalSmoothProjUnchangedAt
import Papers.WP.Proof.AlgebraicGeometry.ActualUnchangedChartSmoothLocus
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSmoothAtLocalFibre

/-! The actual original mark stays smooth on the original smooth closed-fibre branch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [X.IsSeparated]
  (f : X ⟶ Y) [Flat f] [LocallyOfFinitePresentation f] (σ : Y ⟶ X) [IsClosedImmersion σ]
  (hσ : σ ≫ f = 𝟙 Y) (U : X.affineOpens) (hU : U.val ≤ f ⁻¹ᵁ (σ ⁻¹ᵁ U.val))

private abbrev W := σ ⁻¹ᵁ U.val
private abbrev A := Γ(X, U.val)
private abbrev R := Γ(Y, W σ U)
private abbrev hW := U.property.preimage σ
private abbrev fU := Spec.map (f.appLE (W σ U) U.val hU)
private abbrev σU := Spec.map (σ.app U.val)
private abbrev c := actualIdealDualRelativeProj_toBase σ.ker
private abbrev q := c σ ≫ f

include hσ in
/-- On the smooth branch of an actual closed fibre, the section-ideal expansion
is unchanged and the same original point lies in the actual relative smooth locus. -/
theorem actualOriginalSmoothProj_mem_smoothLocus
    [LocallyOfFinitePresentation (q f σ)] (m : Ideal (R σ U)) [m.IsMaximal] :
    let K := R σ U ⧸ m
    letI : Field K := Ideal.Quotient.field m
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
    let s : Spec (R σ U) := ⟨m, inferInstance⟩
    ∀ (x : ↥(pullback i (fU f σ U hU))), SmoothAt (pullback.fst i (fU f σ U hU)) x →
      pullback.snd i (fU f σ U hU) x = σU σ U s →
      ∀ z : actualIdealDualRelativeProj σ.ker, c σ z = σ ((hW σ U).fromSpec s) →
        z ∈ (q f σ).smoothLocus := by
  intro K i s x hxSmooth hx z hz
  let : Field K := Ideal.Quotient.field m
  let : Algebra (R σ U) (A U) := actualAffineSectionAlgebra f σ U hU
  let : Module.Flat (R σ U) (A U) := f.flat_appLE (hW σ U) U.property hU
  let : Algebra.FinitePresentation (R σ U) (A U) := f.finitePresentation_appLE (hW σ U) U.property hU
  let : LocallyOfFinitePresentation (fU f σ U hU) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (f.finitePresentation_appLE (hW σ U) U.property hU)
  have hSm := actualSpec_mem_smoothLocus_of_closedFibre (A := A U) m x hxSmooth
  change pullback.snd i (fU f σ U hU) x ∈ (fU f σ U hU).smoothLocus at hSm
  rw [hx] at hSm
  let x₀ := σU σ U s
  have hChart : U.property.fromSpec ≫ f = fU f σ U hU ≫ (hW σ U).fromSpec :=
    ((hW σ U).SpecMap_appLE_fromSpec f U.property hU).symm
  have hSm₀ := actual_mem_smoothLocus_of_affineChart f (fU f σ U hU) U.property.fromSpec
    (hW σ U).fromSpec hChart x₀ hSm
  have hAt : U.property.fromSpec x₀ = c σ z := by
    rw [hz]
    exact congrArg (fun g : Spec (R σ U) ⟶ X => g s)
      (actualAffineSectionAugmentation_intoOriginal f σ U hU hσ)
  rw [hAt] at hSm₀
  obtain ⟨V, hV, hIso⟩ := actualOriginalSmoothProj_unchangedAffineAtClosedFibre f σ hσ U hU m x hxSmooth hx z hz
  let : IsIso (pullback.snd (c σ) V.property.fromSpec) := hIso
  obtain ⟨v, hv⟩ : c σ z ∈ Set.range V.property.fromSpec := by rwa [V.property.range_fromSpec]
  exact actual_mem_smoothLocus_of_unchangedChart (c σ) f V.property.fromSpec z v hv hSm₀

end WP.AlgebraicGeometry.MarkedCurves
