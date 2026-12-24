import Papers.WP.Proof.AlgebraicGeometry.ActualNormalCurveRationalCartierPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalClosedComponentNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCurveFiniteProjectiveLineMap

/-! Cartier equations at prescribed rational points on original normalizations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1700000 in
-- Spread the prescribed point's actual principal maximal ideal.
/-- A prescribed rational point on an actual normal affine chart of an integral
curve has a Cartier equation on an original affine neighbourhood. -/
theorem actualNormalCurve_prescribed_principalRationalPoint_subopen
    {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] (hDim : topologicalKrullDim X ≤ 1)
    (U : X.Opens) (hU : IsAffineOpen U) [IsIntegrallyClosed Γ(X, U)]
    (p : Spec (CommRingCat.of K) ⟶ X) (hp : p ≫ q = 𝟙 _)
    (hpU : p (IsLocalRing.closedPoint K) ∈ U) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (a : Spec (CommRingCat.of K) ⟶ V.toScheme) (t : Γ(X, V)),
      V ≤ U ∧ IsIntegrallyClosed Γ(X, V) ∧
        a ≫ V.ι = p ∧ RingHom.ker (V.topIso.inv ≫ a.appTop).hom = Ideal.span {t} := by
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let A : CommRingCat := Γ(X, U)
  let _ : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let _ : Nonempty U := ⟨p (IsLocalRing.closedPoint K), hpU⟩
  let _ : IsDomain A := inferInstanceAs (IsDomain Γ(X, U))
  let _ : Algebra K A := (affineGroundConstants q U).hom.toAlgebra
  let _ : Ring.KrullDimLE 1 A := by
    rw [Ring.krullDimLE_iff, Nat.cast_one, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A]
    change topologicalKrullDim (Spec A) ≤ 1
    rw [← IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph]
    exact (topologicalKrullDim_subspace_le X U).trans hDim
  let _ : Ring.DimensionLEOne A :=
    ⟨fun {_} h₁ h₂ ↦ h₂.isMaximal_of_ne_bot h₁⟩
  let _ : IsDedekindDomain A :=
    (isDedekindDomain_iff A (FractionRing A)).mpr
      ⟨inferInstance, inferInstance, inferInstance,
        fun {_} ↦ (isIntegrallyClosed_iff _).mp inferInstance⟩
  have hOver : Spec.map (CommRingCat.ofHom (algebraMap K A)) = hU.fromSpec ≫ q := by
    change Spec.map (affineGroundConstants q U) = hU.fromSpec ≫ q
    rw [← specPreimage_affineGroundConstants hU, Spec.map_preimage]
  have hRange : Set.range p ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint K)]
    exact hpU
  let a₀ := IsOpenImmersion.lift hU.fromSpec p hRange
  have h₀ : a₀ ≫ hU.fromSpec = p := IsOpenImmersion.lift_fac _ _ _
  let aR := Spec.preimage a₀
  have haR : CommRingCat.ofHom (algebraMap K A) ≫ aR = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_id, hOver, ← Category.assoc, h₀]
    exact hp
  let ε : A →ₐ[K] K := { aR.hom with commutes' := fun t ↦ ConcreteCategory.congr_hom haR t }
  let 𝔭 := RingHom.ker ε.toRingHom
  let _ : 𝔭.IsPrime := RingHom.ker_isPrime ε.toRingHom
  let P := Localization.AtPrime 𝔭
  let _ : IsDedekindDomain P := IsLocalization.isDedekindDomain A 𝔭.primeCompl_le_nonZeroDivisors P
  have hLocal : (𝔭.map (algebraMap A P)).IsPrincipal := by
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 P]
    exact maximalIdeal_isPrincipal_of_isDedekindDomain P
  obtain ⟨d, u, hd, _, hu⟩ := actualPrimeIdeal_exists_principalAway A 𝔭 hLocal
  let D := Localization.Away d
  let l := Spec.map (CommRingCat.ofHom (algebraMap A D))
  let _ : IsOpenImmersion l := IsOpenImmersion.of_isLocalization d
  let j := l ≫ hU.fromSpec
  let V := j.opensRange
  let e := j.isoOpensRange
  have hUnit : IsUnit (ε d) := isUnit_iff_ne_zero.mpr hd
  let ε' : D →+* K := IsLocalization.Away.lift d hUnit
  have hComp : ε'.comp (algebraMap A D) = ε.toRingHom := IsLocalization.Away.lift_comp _ _
  have hKer : RingHom.ker ε' = Ideal.span {algebraMap A D u} := by
    rw [← IsLocalization.map_under (Submonoid.powers d) D (RingHom.ker ε')]
    change (Ideal.comap (algebraMap A D) (RingHom.ker ε')).map (algebraMap A D) = _
    rw [RingHom.comap_ker, hComp]
    exact hu
  let a₁ := Spec.map (CommRingCat.ofHom ε')
  let a := a₁ ≫ e.hom
  let eΓ : Γ(X, V) ≅ CommRingCat.of D :=
    V.topIso.symm ≪≫ (Scheme.Γ.mapIso e.op) ≪≫ Scheme.ΓSpecIso (CommRingCat.of D)
  let t := eΓ.inv (algebraMap A D u)
  have hd' : (d : A) ≠ 0 := by
    intro h
    exact hd (h.symm ▸ 𝔭.zero_mem)
  let _ : IsIntegrallyClosed D := isIntegrallyClosed_of_isLocalization D (Submonoid.powers d)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd')
  have hV : V ≤ U := by
    rintro _ ⟨y, rfl⟩
    have h : j y ∈ Set.range hU.fromSpec := ⟨l y, rfl⟩
    rwa [hU.range_fromSpec] at h
  refine ⟨V, isAffineOpen_opensRange j, a, t, hV,
    IsIntegrallyClosed.of_equiv eΓ.commRingCatIsoToRingEquiv.symm, ?_, ?_⟩
  · have hAl : a₁ ≫ l = a₀ := by
      change Spec.map (CommRingCat.ofHom ε') ≫
        Spec.map (CommRingCat.ofHom (algebraMap A D)) = a₀
      rw [← Spec.map_comp, ← Spec.map_preimage a₀]
      exact congrArg Spec.map (CommRingCat.hom_ext hComp)
    change (a₁ ≫ e.hom) ≫ V.ι = p
    rw [Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
    change a₁ ≫ l ≫ hU.fromSpec = p
    rw [← Category.assoc, hAl, h₀]
  · have hMap : ((V.topIso.inv ≫ a.appTop) ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom =
        ε'.comp eΓ.hom.hom := by
      change CommRingCat.Hom.hom ((V.topIso.inv ≫ (a₁ ≫ e.hom).appTop) ≫
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom) = _
      rw [Scheme.Hom.comp_appTop, Category.assoc, Category.assoc, Scheme.ΓSpecIso_naturality]
      rfl
    have hK : RingHom.ker (V.topIso.inv ≫ a.appTop).hom =
        RingHom.ker ((V.topIso.inv ≫ a.appTop) ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom := by
      ext z
      simp only [RingHom.mem_ker, CommRingCat.hom_comp, RingHom.comp_apply]
      exact (map_eq_zero_iff _
        (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective).symm
    rw [hK, hMap, ← RingHom.comap_ker, hKer]
    have ht : Ideal.span {algebraMap A D u} = (Ideal.span {t}).map eΓ.hom.hom := by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun z : D => Ideal.span ({z} : Set D))
        (eΓ.commRingCatIsoToRingEquiv.apply_symm_apply _).symm
    rw [ht]
    exact Ideal.comap_map_of_bijective _ eΓ.commRingCatIsoToRingEquiv.bijective

/-- A prescribed rational point on an actual normal affine chart of an integral
curve has a Cartier equation on an original affine neighbourhood. -/
theorem actualNormalCurve_prescribed_principalRationalPoint
    {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] (hDim : topologicalKrullDim X ≤ 1)
    (U : X.Opens) (hU : IsAffineOpen U) [IsIntegrallyClosed Γ(X, U)]
    (p : Spec (CommRingCat.of K) ⟶ X) (hp : p ≫ q = 𝟙 _)
    (hpU : p (IsLocalRing.closedPoint K) ∈ U) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (a : Spec (CommRingCat.of K) ⟶ V.toScheme) (t : Γ(X, V)),
      a ≫ V.ι = p ∧ RingHom.ker (V.topIso.inv ≫ a.appTop).hom = Ideal.span {t} := by
  obtain ⟨V, hV, a, t, _, _, ha, ht⟩ :=
    actualNormalCurve_prescribed_principalRationalPoint_subopen q hDim U hU p hp hpU
  exact ⟨V, hV, a, t, ha, ht⟩

set_option maxHeartbeats 1700000 in
-- Refine the actual affine normalization chart by a distinguished open in the prescribed neighborhood.
/-- Inside any prescribed neighborhood of an actual normalized
rational point there is an affine normal Cartier chart for that point. -/
theorem actualIntegralCurveNormalization_prescribed_principalRationalPoint_subopen
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] (hDim : topologicalKrullDim X = 1)
    (p : Spec (CommRingCat.of K) ⟶ actualIntegralSchemeNormalization X)
    (hp : p ≫ actualIntegralSchemeNormalizationMap X ≫ q = 𝟙 _)
    (O : (actualIntegralSchemeNormalization X).Opens) (hpO : p (IsLocalRing.closedPoint K) ∈ O) :
    let N := actualIntegralSchemeNormalization X
    ∃ (V : N.Opens) (_ : IsAffineOpen V) (a : Spec (CommRingCat.of K) ⟶ V.toScheme) (t : Γ(N, V)),
      V ≤ O ∧ IsIntegrallyClosed Γ(N, V) ∧
        a ≫ V.ι = p ∧ RingHom.ker (V.topIso.inv ≫ a.appTop).hom = Ideal.span {t} := by
  let N := actualIntegralSchemeNormalization X
  let ν := actualIntegralSchemeNormalizationMap X
  let _ : IsFinite ν := actualIntegralSchemeNormalizationMap_finite q
  have hN := actualIntegralCurveNormalization_dimension_eq_one q hDim
  let x := p (IsLocalRing.closedPoint K)
  obtain ⟨U, hU, hx, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens)) (x := ν x) (by simp)
  let _ : Nonempty U := ⟨ν x, hx⟩
  let A := Γ(X, U)
  let _ : IsFractionRing A X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  let _ : IsIntegrallyClosed (integralClosure A X.functionField) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension X.functionField
  let W := ν ⁻¹ᵁ U
  let _ : Nonempty W := ⟨x, hx⟩
  let _ : IsIntegrallyClosed Γ(N, W) := IsIntegrallyClosed.of_equiv
    (actualIntegralSchemeNormalization_affineSectionsIso X U hU).symm.commRingCatIsoToRingEquiv
  let hW := hU.preimage ν
  obtain ⟨f, hf, hxf⟩ := hW.exists_basicOpen_le ⟨x, hpO⟩ hx
  have hf' : f ≠ 0 := by
    intro h
    simp [h] at hxf
  let _ := hW.isLocalization_basicOpen f
  let _ : IsIntegrallyClosed Γ(N, N.basicOpen f) := isIntegrallyClosed_of_isLocalization _
    (Submonoid.powers f) (powers_le_nonZeroDivisors_of_noZeroDivisors hf')
  obtain ⟨V, hV, a, t, hVf, hNormal, ha, ht⟩ :=
    actualNormalCurve_prescribed_principalRationalPoint_subopen (ν ≫ q) hN.le
      (N.basicOpen f) (hW.basicOpen f) p hp hxf
  exact ⟨V, hV, a, t, hVf.trans hf, hNormal, ha, ht⟩

set_option maxHeartbeats 1700000 in
-- Work on the inverse image of an actual affine open containing the prescribed point.
/-- Every prescribed rational point of the original normalization of a proper
integral curve has a Cartier equation on an actual affine open. -/
theorem actualIntegralCurveNormalization_prescribed_principalRationalPoint
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] (hDim : topologicalKrullDim X = 1)
    (p : Spec (CommRingCat.of K) ⟶ actualIntegralSchemeNormalization X)
    (hp : p ≫ actualIntegralSchemeNormalizationMap X ≫ q = 𝟙 _) :
    let N := actualIntegralSchemeNormalization X
    ∃ (V : N.Opens) (_ : IsAffineOpen V) (a : Spec (CommRingCat.of K) ⟶ V.toScheme) (t : Γ(N, V)),
      a ≫ V.ι = p ∧ RingHom.ker (V.topIso.inv ≫ a.appTop).hom = Ideal.span {t} := by
  let N := actualIntegralSchemeNormalization X
  let ν := actualIntegralSchemeNormalizationMap X
  let _ : IsFinite ν := actualIntegralSchemeNormalizationMap_finite q
  have hN := actualIntegralCurveNormalization_dimension_eq_one q hDim
  let x := p (IsLocalRing.closedPoint K)
  obtain ⟨U, hU, hx, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens)) (x := ν x) (by simp)
  let _ : Nonempty U := ⟨ν x, hx⟩
  let A := Γ(X, U)
  let _ : IsFractionRing A X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  let _ : IsIntegrallyClosed (integralClosure A X.functionField) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension X.functionField
  let V := ν ⁻¹ᵁ U
  let _ : IsIntegrallyClosed Γ(N, V) := IsIntegrallyClosed.of_equiv
    (actualIntegralSchemeNormalization_affineSectionsIso X U hU).symm.commRingCatIsoToRingEquiv
  exact actualNormalCurve_prescribed_principalRationalPoint (ν ≫ q) hN.le V (hU.preimage ν) p hp hx

set_option maxHeartbeats 1200000 in
-- Use the native structure cohomology and Cartier equation of this same normalization.
/-- Through a prescribed rational point of a true normalized nodal
component, there is a finite map with that point as the entire pole
support on the actual component. -/
theorem exists_actualNodalNormalizedComponent_finiteProjectiveLineMap_prescribedPole
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X A : Scheme.{0}} [IsNoetherian X]
    [IsReduced X] [IsReduced A] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (hNodal : AtWorstNodal q) (i : A ⟶ X) [IsClosedImmersion i]
    (hI : Set.range i ∈ irreducibleComponents X) :
    let _ : IsIntegral A := actualReducedClosedComponent_isIntegral i hI
    let N := actualIntegralSchemeNormalization A
    let r := actualIntegralSchemeNormalizationMap A ≫ i ≫ q
    ∀ (p : Spec (CommRingCat.of K) ⟶ N), p ≫ r = 𝟙 _ →
      ∃ f : N ⟶ projectiveLine K, f ≫ lineStructureMorphism K = r ∧ IsFinite f ∧
        ((f ⁻¹ᵁ (linePolynomialChart K false).opensRange : Set N) = (Set.range p)ᶜ) := by
  intro hA N r p hp
  let _ : IsIntegral A := hA
  let a := i ≫ q
  let ν := actualIntegralSchemeNormalizationMap A
  let _ : IsFinite ν := actualIntegralSchemeNormalizationMap_finite a
  let _ : IsProper r := inferInstanceAs (IsProper (ν ≫ a))
  have hA₁ := actualNodal_closedComponent_dimension_eq_one q hNodal i hI
  have hN₁ := actualIntegralCurveNormalization_dimension_eq_one a hA₁
  let _ : Module.Finite K (nativeStructureCohomology r 1) :=
    actualProperIntegralCurve_nativeH1_finite r hN₁
  obtain ⟨V, hV, t, u, ht, hu⟩ :=
    actualIntegralCurveNormalization_prescribed_principalRationalPoint a hA₁ p hp
  have htGround : t ≫ V.ι ≫ r = 𝟙 _ := by rw [← Category.assoc, ht, hp]
  obtain ⟨f, hf, hFin, hPole⟩ :=
    exists_actualIntegralCurve_finiteProjectiveLineMap_prescribedPole r hN₁ V hV t htGround u hu
  exact ⟨f, hf, hFin, ht ▸ hPole⟩

end WP.AlgebraicGeometry.MarkedCurves
