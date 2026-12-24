import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionAugmentation
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedMarkAffineAugmentation
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothFieldMarkRegularAtPrime
import Papers.WP.Proof.AlgebraicGeometry.RelativeOriginalSmoothMarkLocalIdeal
import Papers.WP.Proof.AlgebraicGeometry.RegularPrincipalIdealCanonicalLine

/-! The actual original marking line at the smooth point of its own closed affine fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  (f : X ⟶ Y) [Flat f] (σ : Y ⟶ X) [IsClosedImmersion σ]
  (hσ : σ ≫ f = 𝟙 Y) (U : X.affineOpens) (hU : U.val ≤ f ⁻¹ᵁ (σ ⁻¹ᵁ U.val))

private abbrev W := σ ⁻¹ᵁ U.val
private abbrev A := Γ(X, U.val)
private abbrev R := Γ(Y, W σ U)
private abbrev I := σ.ker.ideal U
private abbrev hW := U.property.preimage σ
private abbrev fU := Spec.map (f.appLE (W σ U) U.val hU)
private abbrev σU := Spec.map (σ.app U.val)

omit [IsLocallyNoetherian Y] in
include hσ in
/-- A smooth point of the actual closed affine fibre gives the genuine
original line near its marking, via the actual localized augmentation. -/
theorem actualOriginalClosedMarkLine_ofClosedFibreSmooth (m : Ideal (R σ U)) [m.IsMaximal] :
    let K := R σ U ⧸ m
    letI : Field K := Ideal.Quotient.field m
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
    let s : Spec (R σ U) := ⟨m, inferInstance⟩
    ∀ (x : ↥(pullback i (fU f σ U hU))), SmoothAt (pullback.fst i (fU f σ U hU)) x →
      pullback.snd i (fU f σ U hU) x = σU σ U s →
      ∃ V : X.affineOpens, V ≤ U ∧ σ ((hW σ U).fromSpec s) ∈ V.val ∧
        Nonempty (IdealDualCoefficientCokernel (I σ V) ≃ₗ[A V ⧸ I σ V] A V ⧸ I σ V) := by
  intro K i s x hSmooth hx
  let : Field K := Ideal.Quotient.field m
  let : IsNoetherianRing (A U) := IsLocallyNoetherian.component_noetherian U
  let : Algebra (R σ U) (A U) := actualAffineSectionAlgebra f σ U hU
  let : Module.Flat (R σ U) (A U) := (f.flat_appLE (hW σ U) U.property hU)
  let ε := actualAffineSectionAugmentation f σ U hU hσ
  let J := m.map (algebraMap (R σ U) (A U))
  let F := (A U) ⧸ J
  let ψ := relativeClosedMarkFibreAugmentation ε m
  let t₀ : PrimeSpectrum F := ⟨RingHom.ker ψ.toRingHom, RingHom.ker_isPrime ψ.toRingHom⟩
  let e := relativeNodeAffineClosedFibreIso (A := A U) m
  let p := Spec.map (CommRingCat.ofHom (algebraMap K F))
  have he : e.hom ≫ pullback.fst i (fU f σ U hU) = p := relativeNodeAffineClosedFibreIso_ground (A := A U) m
  have he' : e.inv ≫ p = pullback.fst i (fU f σ U hU) := by rw [← he, Iso.inv_hom_id_assoc]
  let r := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  have hr : e.hom ≫ pullback.snd i (fU f σ U hU) = r := relativeNodeAffineClosedFibreIso_source (A := A U) m
  have ht : e.inv x = t₀ := by
    apply PrimeSpectrum.comap_injective_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    change r (e.inv x) = r t₀
    have hr' : e.inv ≫ r = pullback.snd i (fU f σ U hU) := by rw [← hr, Iso.inv_hom_id_assoc]
    rw [← Scheme.Hom.comp_apply, hr']
    refine hx.trans ?_
    apply PrimeSpectrum.ext
    exact (relativeClosedMarkFibreAugmentation_ker_comap ε m).symm
  have hLocal := smoothAt_transport e.symm p he' hSmooth
  change SmoothAt p (e.inv x) at hLocal
  rw [ht] at hLocal
  have hR := actualSmoothFieldMark_regularAtPrime ψ hLocal
  obtain ⟨g, hg, hg'⟩ := relativeOriginalSmoothMark_localRegularPrincipal ε m hR
  let P := relativeClosedMarkPrime ε m
  let L := Localization.AtPrime P
  let M := Localization.AtPrime m
  let a := algebraMap (A U) L
  let : Algebra M L := relativeClosedMarkLocalAlgebra ε m
  let b := (relativeClosedMarkLocalAugmentation ε m).toRingHom
  have hb : RingHom.ker b = (I σ U).map a := by
    have hEval : RingHom.ker ε.toRingHom = I σ U := actualAffineSectionAugmentation_ker f σ U hU hσ
    exact (relativeClosedMarkLocalAugmentation_ker ε m).trans (congrArg (fun J : Ideal (A U) => J.map a) hEval)
  have hG : (I σ U).map a = Ideal.span {g} := by
    have hEval : RingHom.ker ε.toRingHom = I σ U := actualAffineSectionAugmentation_ker f σ U hU hσ
    exact (congrArg (fun J : Ideal (A U) => J.map a) hEval.symm).trans hg
  let E := regularPrincipalIdealCanonicalLine ((I σ U).map a) g hG hg'
  let pₘ : PrimeSpectrum M := ⟨IsLocalRing.maximalIdeal M, inferInstance⟩
  let y := (hW σ U).fromSpec s
  have hy : σ y ∈ U.val := by
    have h : y ∈ (W σ U : Set Y) := by
      rw [← (hW σ U).range_fromSpec]
      exact ⟨s, rfl⟩
    exact h
  have hcomp : b.comp a = (algebraMap (R σ U) M).comp ε.toRingHom :=
    RingHom.ext (Localization.localRingHom_to_map P m ε.toRingHom rfl)
  have hm : Spec.map (CommRingCat.ofHom (algebraMap (R σ U) M)) pₘ = s := by
    apply PrimeSpectrum.ext
    change (IsLocalRing.maximalIdeal M).comap (algebraMap (R σ U) M) = m
    exact IsLocalization.AtPrime.under_maximalIdeal M m
  have hpoint : U.property.fromSpec (Spec.map (CommRingCat.ofHom (b.comp a)) pₘ) = σ y := by
    rw [hcomp, show CommRingCat.ofHom ((algebraMap (R σ U) M).comp ε.toRingHom) =
      CommRingCat.ofHom ε.toRingHom ≫ CommRingCat.ofHom (algebraMap (R σ U) M) from rfl, Spec.map_comp]
    rw [Scheme.Hom.comp_apply, hm]
    exact congrArg (fun k : Spec (R σ U) ⟶ X => k s) (actualAffineSectionAugmentation_intoOriginal f σ U hU hσ)
  exact actualClosedMarkLine_neighbourhoodOfAffineAugmentation σ U a b
    ((RingHom.flat_algebraMap_iff (R := A U) (S := L)).mpr (IsLocalization.flat L P.primeCompl)) hb pₘ y hy hpoint E

end WP.AlgebraicGeometry.MarkedCurves
