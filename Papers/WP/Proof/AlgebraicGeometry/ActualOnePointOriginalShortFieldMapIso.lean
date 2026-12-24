import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedComplement
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualProperMapIsoFromDenseMarkedValuationComplements
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothRationalStalkPrincipal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointFieldIntegralDescent

/-! The original affine comparison on the marked complement determines a projective isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective
open ActualRelativeCanonicalModuleFrame

variable {K : Type} [Field K]

private theorem fieldSection_range_le_open {X Y : Scheme.{0}}
    (s : Spec (CommRingCat.of K) ⟶ X) (j : Y ⟶ X)
    (h : s (IsLocalRing.closedPoint K) ∈ Set.range j) : Set.range s ⊆ Set.range j := by
  rintro _ ⟨z, rfl⟩
  have hz := congrArg s (Subsingleton.elim z (IsLocalRing.closedPoint K))
  exact hz.symm ▸ h

set_option maxHeartbeats 1900000 in
-- The actual rational section gives the evaluation kernel on a standard smooth chart.
private theorem smoothLineSection_stalk_maximalIdeal_isPrincipal {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 1 q]
    (s : Spec (CommRingCat.of K) ⟶ X) (hs : s ≫ q = 𝟙 _) :
    (IsLocalRing.maximalIdeal (X.presheaf.stalk (s (IsLocalRing.closedPoint K)))).IsPrincipal := by
  let x := s (IsLocalRing.closedPoint K)
  let : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  obtain ⟨V, _, U, hU, hxU, hVU, hStd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := q) x
  have hTop : V = ⊤ := top_unique fun z _ => Subsingleton.elim (q x) z ▸ hVU hxU
  subst V
  let A := Γ(X, U)
  let : Algebra K A := actualOpenGroundAlgebra q U
  let c : CommRingCat.of K ⟶ A := CommRingCat.ofHom (algebraMap K A)
  have hC : c = affineGroundConstants q U := by
    change (WP.Geometry.GroundSections.constants q ≫
      X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) = affineGroundConstants q U
    exact Category.assoc _ _ _
  let : Algebra.IsStandardSmoothOfRelativeDimension 1 K A := by
    apply (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 1)).mp
    rw [show algebraMap K A = (affineGroundConstants q U).hom from
      congrArg (fun v : CommRingCat.of K ⟶ A => v.hom) hC]
    exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)).right
      (q.appLE ⊤ U hVU).hom (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv hStd
  have hGround : Spec.map c = hU.fromSpec ≫ q := by
    rw [hC, ← specPreimage_affineGroundConstants hU, Spec.map_preimage]
  let r := fieldSection_range_le_open s U.ι ⟨⟨x, hxU⟩, rfl⟩
  let sU := IsOpenImmersion.lift U.ι s r
  have hsU : sU ≫ U.ι = s := IsOpenImmersion.lift_fac _ _ _
  let e := Spec.preimage (sU ≫ hU.isoSpec.hom)
  have he : c ≫ e = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_id, hGround]
    calc
      _ = sU ≫ (hU.isoSpec.hom ≫ hU.fromSpec) ≫ q := by simp only [Category.assoc]
      _ = _ := by rw [hU.isoSpec_hom_fromSpec, ← Category.assoc, hsU, hs]
  let ε : A →ₐ[K] K :=
    { __ := e.hom
      commutes' := fun k => ConcreteCategory.congr_hom he k }
  have hPoint : sU (IsLocalRing.closedPoint K) = (⟨x, hxU⟩ : U.toScheme) := by
    apply U.ι.isOpenEmbedding.injective
    exact congrArg (fun f : Spec (CommRingCat.of K) ⟶ X => f (IsLocalRing.closedPoint K)) hsU
  have hEval : Spec.map e (IsLocalRing.closedPoint K) = hU.isoSpec.hom ⟨x, hxU⟩ := by
    rw [Spec.map_preimage]
    exact congrArg hU.isoSpec.hom hPoint
  have hKer := congrArg PrimeSpectrum.asIdeal hEval
  change (IsLocalRing.maximalIdeal K).comap e.hom = _ at hKer
  rw [IsLocalRing.maximalIdeal_eq_bot] at hKer
  let S := X.presheaf.stalk x
  let : Algebra A S := (X.presheaf.germ U x hxU).hom.toAlgebra
  let m := RingHom.ker ε.toRingHom
  let : m.IsPrime := RingHom.ker_isPrime ε.toRingHom
  let : IsLocalization.AtPrime S m := by
    have hCompl : m.primeCompl = (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl := by
      ext r
      change r ∉ m ↔ r ∉ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
      rw [show m = (hU.primeIdealOf ⟨x, hxU⟩).asIdeal from hKer]
    change IsLocalization m.primeCompl S
    rw [hCompl]
    exact hU.isLocalization_stalk ⟨x, hxU⟩
  exact actualStandardSmoothLineLocalization_maximalIdeal_isPrincipal ε S

private theorem valuationRing_at_smoothFieldSection {X : Scheme.{0}} [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (s : Spec (CommRingCat.of K) ⟶ X) (hs : s ≫ q = 𝟙 _)
    (hSmooth : SmoothAt q (s (IsLocalRing.closedPoint K))) :
    ValuationRing (X.presheaf.stalk (s (IsLocalRing.closedPoint K))) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  obtain ⟨U, j, hJ, y, hy, hSmoothJ⟩ := hSmooth
  let := hJ
  let := hSmoothJ
  let r := fieldSection_range_le_open s j ⟨y, hy⟩
  let t := IsOpenImmersion.lift j s r
  have ht : t ≫ j = s := IsOpenImmersion.lift_fac _ _ _
  have hOver : t ≫ (j ≫ q) = 𝟙 _ := by rw [← Category.assoc, ht, hs]
  have hPoint : t (IsLocalRing.closedPoint K) = y := by
    apply j.isOpenEmbedding.injective
    exact (congrArg (fun f : Spec (CommRingCat.of K) ⟶ X => f (IsLocalRing.closedPoint K)) ht).trans
      hy.symm
  have hP := smoothLineSection_stalk_maximalIdeal_isPrincipal (j ≫ q) t hOver
  rw [hPoint] at hP
  obtain ⟨u, hu⟩ := hP
  let e := (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv
  have hPrincipal : (IsLocalRing.maximalIdeal (X.presheaf.stalk (j y))).IsPrincipal := by
    refine ⟨e.symm u, ?_⟩
    change IsLocalRing.maximalIdeal (X.presheaf.stalk (j y)) = Ideal.span {e.symm u}
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal e.symm, hu, Ideal.map_span, Set.image_singleton]
  rw [hy] at hPrincipal
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
    (X.presheaf.stalk (s (IsLocalRing.closedPoint K)))).out 5 2).mp hPrincipal

variable [CharZero K]

set_option maxHeartbeats 1750000 in
-- Both actual original marks supply valuations before the proper-map comparison.
/-- An original morphism whose restriction identifies the literal marked complement with the
original affine `Z`-chart is an isomorphism. At each omitted point the original stalk is a
valuation ring, so equality on that dense open determines the proper extension. -/
theorem actualStableOnePoint_shortProjectiveMap_isIso_of_markedComplementIso
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) 1 1) (A B : K)
    (f : F.prestable.curve ⟶ projectiveCurve K A B)
    (hBase : f ≫ toBase K A B = F.prestable.projection)
    (V : F.prestable.curve.Opens)
    (hV : (V : Set F.prestable.curve) = (Set.range (F.prestable.marks 0))ᶜ)
    (hNonempty : (V : Set F.prestable.curve).Nonempty)
    (e : V.toScheme ≅ (chartOpen K A B 2).toScheme)
    (hRestrict : V.ι ≫ f = e.hom ≫ (chartOpen K A B 2).ι) : IsIso f := by
  let X := F.prestable.curve
  let Y := projectiveCurve K A B
  let q := F.prestable.projection
  let p := toBase K A B
  let σ := F.prestable.marks (0 : Fin 1)
  let τ := mark K A B
  let Z := chartOpen K A B 2
  let k := IsLocalRing.closedPoint K
  let : IsIntegral X := actualStableOnePointField_isIntegral_overField F
  let : IsIntegral Y := projectiveCurve_isIntegral K A B
  let : IsProper q := F.prestable.proper
  let : IsProper p := toBase_isProper K A B
  have hSmoothY : SmoothAt p (τ k) := by
    refine ⟨Spec (CommRingCat.of (SmoothMarkRing K A B)), smoothMarkIntoCurve K A B,
      smoothMarkIntoCurve_isOpenImmersion K A B, smoothMarkLift K A B k, ?_,
      smoothMarkIntoCurve_relativeDimensionOne K A B⟩
    exact congrArg (fun f : Spec (CommRingCat.of K) ⟶ Y => f k) (smoothMarkLift_factor K A B)
  let : ValuationRing (X.presheaf.stalk (σ k)) :=
    valuationRing_at_smoothFieldSection q σ (F.prestable.section_eq 0)
      (actualStableMark_smoothAt_overField F 0 k)
  let : ValuationRing (Y.presheaf.stalk (τ k)) :=
    valuationRing_at_smoothFieldSection p τ (mark_section K A B) hSmoothY
  have hZ : (Z : Set Y) = (Set.range τ)ᶜ := by
    rw [range_mark_eq_complement_affineChart K A B, compl_compl]
  have omittedX (x : X) (hx : x ≠ σ k) : x ∈ V := by
    change x ∈ (V : Set X)
    rw [hV]
    rintro ⟨z, rfl⟩
    exact hx (congrArg σ (Subsingleton.elim z k))
  have omittedY (y : Y) (hy : y ≠ τ k) : y ∈ Z := by
    change y ∈ (Z : Set Y)
    rw [hZ]
    rintro ⟨z, rfl⟩
    exact hy (congrArg τ (Subsingleton.elim z k))
  have hNonemptyZ : (Z : Set Y).Nonempty := by
    obtain ⟨v, hv⟩ := hNonempty
    let w := e.hom (⟨v, hv⟩ : V.toScheme)
    exact ⟨w.val, w.property⟩
  exact actualProperMap_isIso_of_denseMarkedValuationComplements q p f hBase V Z
    (V.2.dense hNonempty) (Z.2.dense hNonemptyZ) (σ k) (τ k) omittedX omittedY e hRestrict

end WP.AlgebraicGeometry.MarkedCurves
