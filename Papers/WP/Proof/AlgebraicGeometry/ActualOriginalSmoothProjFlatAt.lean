import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionAugmentation
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothClosedFibreLocalMark
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualProjRegularFlatAt

/-! Actual flat source charts of the original expansion above the smooth closed marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X]
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  (f : X ⟶ Y) [Flat f] (σ : Y ⟶ X) [IsClosedImmersion σ]
  (hσ : σ ≫ f = 𝟙 Y) (U : X.affineOpens) (hU : U.val ≤ f ⁻¹ᵁ (σ ⁻¹ᵁ U.val))

private abbrev W := σ ⁻¹ᵁ U.val
private abbrev A := Γ(X, U.val)
private abbrev R := Γ(Y, W σ U)
private abbrev hW := U.property.preimage σ
private abbrev fU := Spec.map (f.appLE (W σ U) U.val hU)
private abbrev σU := Spec.map (σ.app U.val)
private abbrev c := actualIdealDualRelativeProj_toBase σ.ker

include hσ in
/-- Above the smooth point of its own actual closed fibre, the original
marking expansion has a flat source chart through every point above the mark. -/
theorem actualOriginalSmoothProj_flatChartAtClosedFibre
    (m : Ideal (R σ U)) [m.IsMaximal] :
    let K := R σ U ⧸ m
    letI : Field K := Ideal.Quotient.field m
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
    let s : Spec (R σ U) := ⟨m, inferInstance⟩
    ∀ (x : ↥(pullback i (fU f σ U hU))), SmoothAt (pullback.fst i (fU f σ U hU)) x →
      pullback.snd i (fU f σ U hU) x = σU σ U s →
      ∀ (z : actualIdealDualRelativeProj σ.ker), c σ z = σ ((hW σ U).fromSpec s) →
        ∃ (Q : Scheme.{0}) (j : Q ⟶ actualIdealDualRelativeProj σ.ker) (q : Q),
          j q = z ∧ Flat j ∧ Flat (j ≫ c σ ≫ f) := by
  intro K i s x hxSmooth hx z hz
  let : Field K := Ideal.Quotient.field m
  let : IsNoetherianRing (A U) := IsLocallyNoetherian.component_noetherian U
  let : Algebra (R σ U) (A U) := actualAffineSectionAlgebra f σ U hU
  let : Module.Flat (R σ U) (A U) := f.flat_appLE (hW σ U) U.property hU
  let ε := actualAffineSectionAugmentation f σ U hU hσ
  let P := relativeClosedMarkPrime ε m
  let L := Localization.AtPrime P
  let : Module.Flat (A U) L := IsLocalization.flat L P.primeCompl
  obtain ⟨r, hr, hr'⟩ := actualSmoothClosedFibreMark_localRegularPrincipal ε m x hxSmooth hx
  have hε : RingHom.ker ε.toRingHom = σ.ker.ideal U := actualAffineSectionAugmentation_ker f σ U hU hσ
  have h : (σ.ker.ideal U).map (algebraMap (A U) L) = Ideal.span {r} :=
    (congrArg (fun J : Ideal (A U) => J.map (algebraMap (A U) L)) hε.symm).trans hr
  let t : Spec (CommRingCat.of L) := ⟨IsLocalRing.maximalIdeal L, inferInstance⟩
  have ht : Spec.map (CommRingCat.ofHom (algebraMap (A U) L)) t = σU σ U s := by
    apply PrimeSpectrum.ext
    change (IsLocalRing.maximalIdeal L).comap (algebraMap (A U) L) = P
    exact IsLocalization.AtPrime.under_maximalIdeal L P
  have hz' : (Spec.map (CommRingCat.ofHom (algebraMap (A U) L)) ≫ U.property.fromSpec) t = c σ z := by
    rw [Scheme.Hom.comp_apply, ht, hz]
    exact congrArg (fun g : Spec (R σ U) ⟶ X => g s) (actualAffineSectionAugmentation_intoOriginal f σ U hU hσ)
  exact actualIdealDualRelativeProj_regularPrincipalFlatChartAt σ.ker f U L r h hr' z t hz'

end WP.AlgebraicGeometry.MarkedCurves
