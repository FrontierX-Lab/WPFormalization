import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedCanonicalAffineNodalSmoothOverlap

/-! The same actual affine conductor comparison can be chosen at
smooth points, with the genuine conductor generator equal to one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits KaehlerDifferential TensorProduct
open TopologicalSpace
open scoped TensorProduct
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j)
private abbrev s := pullback.fst (v e j) (actualNodalSmoothComplement q).ι
private abbrev d := actualNormalizedComponentConductorι q e j
private abbrev scalar (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

set_option maxRecDepth 2600 in
set_option maxHeartbeats 4100000 in
-- Stay in the two actual affine frame charts and factor through the literal normalized smooth open.
omit [IsAlgClosed K] in
/-- The original normalized point over the smooth locus has an
actual affine conductor comparison with generator one. -/
theorem exists_actualNormalizedCanonicalAffineNodalData_atSmooth
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
    (G : ∀ y : N e j, ActualRelativeCanonicalModuleFrame (v e j ≫ q) y)
    (hNodal : AtWorstNodal q) (y : N e j) (hy : SmoothAt q (v e j y)) :
    ∃ C : ActualNormalizedCanonicalAffineNodalData q e j F G y, C.generator = 1 := by
  let x := v e j y
  let A := (F x).ring
  let B := (G y).ring
  let a := (F x).toOriginal
  let b := (G y).toOriginal
  let S := actualNodalSmoothComplement q
  let h₀ := s q e j
  let W := h₀.opensRange ⊓ ((G y).originalOpen ⊓ (v e j) ⁻¹ᵁ (F x).originalOpen)
  have hw₀ : y ∈ h₀.opensRange := by
    rw [Scheme.Hom.opensRange_pullbackFst]
    change v e j y ∈ S.ι.opensRange
    rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange, Scheme.Opens.range_ι]
    change v e j y ∉ Set.range (actualNodalSingularι q)
    rw [actualNodalSingularι_range]
    exact fun h ↦ h hy
  have hyW : y ∈ W := ⟨hw₀, (G y).originalOpen_mem, (F x).originalOpen_mem⟩
  obtain ⟨_, ⟨U₀, hU, rfl⟩, hyU, hUW⟩ :=
    (N e j).isBasis_affineOpens.exists_subset_of_mem_open hyW W.isOpen
  let U : (N e j).affineOpens := ⟨U₀, hU⟩
  let Y := U.val.toScheme
  let : IsAffine Y := U.property
  let E := Γ(Y, ⊤)
  let k := Y.isoSpec.inv ≫ U.val.ι
  have hk (z : Spec E) : k z ∈ W := hUW (Y.isoSpec.inv z).property
  have ha : Set.range (k ≫ v e j) ⊆ Set.range a := by
    rintro _ ⟨z, rfl⟩
    exact (hk z).2.2
  have hb : Set.range k ⊆ Set.range b := by
    rintro _ ⟨z, rfl⟩
    exact (hk z).2.1
  have hs : Set.range k ⊆ Set.range h₀ := by
    rintro _ ⟨z, rfl⟩
    exact (hk z).1
  let : IsOpenImmersion k := inferInstance
  let kA := IsOpenImmersion.lift a (k ≫ v e j) ha
  let kB := IsOpenImmersion.lift b k hb
  let kS := IsOpenImmersion.lift h₀ k hs
  have hA : kA ≫ a = k ≫ v e j := IsOpenImmersion.lift_fac _ _ _
  have hB : kB ≫ b = k := IsOpenImmersion.lift_fac _ _ _
  have hS : kS ≫ h₀ = k := IsOpenImmersion.lift_fac _ _ _
  let t := pullback.snd (v e j) S.ι
  let : IsOpenImmersion t := actualNormalizedComponent_openImmersion_overSmoothComplement q e j
  have hC : k ≫ v e j = kS ≫ t ≫ S.ι := by
    rw [← hS, Category.assoc]
    exact congrArg (kS ≫ ·) pullback.condition
  let : IsOpenImmersion kS := inferInstance
  let : IsOpenImmersion (k ≫ v e j) := hC ▸ inferInstanceAs (IsOpenImmersion (kS ≫ t ≫ S.ι))
  let : IsOpenImmersion (kA ≫ a) := hA ▸ inferInstanceAs (IsOpenImmersion (k ≫ v e j))
  let : IsOpenImmersion kA := IsOpenImmersion.of_comp kA a
  let : IsOpenImmersion (kB ≫ b) := hB ▸ inferInstanceAs (IsOpenImmersion k)
  let : IsOpenImmersion kB := IsOpenImmersion.of_comp kB b
  let := (F x).ground
  let := (G y).ground
  let := actualAffineMapAlgebra kA
  let := actualAffineMapAlgebra kB
  let al := actualAffineMapAlgebra (k ≫ v e j ≫ q)
  let := al
  let : Algebra.Etale A E := actualAffineMapAlgebra_etale kA
  have hg : k ≫ v e j ≫ q = scalar K E := (Spec.map_preimage _).symm
  let : IsScalarTower K A E := by
    apply IsScalarTower.of_algebraMap_eq
    have h : scalar A E ≫ scalar K A = scalar K E := by
      have hA' : scalar A E = kA := actualAffineMapAlgebra_SpecMap kA
      have hAq : a ≫ q = scalar K A := (F x).projection_eq
      rw [hA', ← hAq, ← Category.assoc, hA, Category.assoc]
      exact hg
    rw [← Spec.map_comp] at h
    intro r
    exact (ConcreteCategory.congr_hom (Spec.map_injective h) r).symm
  let : SmoothOfRelativeDimension 1 (v e j ≫ q) := by
    rw [v, Category.assoc]
    exact actualReducedCurveComponentNormalization_smoothOfRelativeDimension q hNodal e j
  have hSmooth : SmoothOfRelativeDimension 1 (scalar K E) := hg ▸
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (k ≫ v e j ≫ q))
  let Ls := ActualRelativeAffineCanonicalLine.smooth hSmooth
  let L := (F x).line
  let β := (L.extensionCompare (T := E) Ls).val ≪≫ₗ TensorProduct.lid E Ω[E⁄K]
  have hβ (f : A) :
      β ((1 : E) ⊗ₜ[A] L.fundamental (D K A f)) = (1 : E) • D K E (algebraMap A E f) := by
    let ω := D K E (algebraMap A E f)
    have hμ : L.extensionFundamental (T := E) ω = (1 : E) ⊗ₜ[A] L.fundamental (D K A f) := by
      change (AlgebraTensorModule.lTensor E E L.fundamental)
        ((tensorKaehlerEquivOfFormallyEtale K A E).symm ω) = _
      rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, AlgebraTensorModule.lTensor_tmul]
    have ht := DFunLike.congr_fun (L.extensionCompare (T := E) Ls).property ω
    change (L.extensionCompare (T := E) Ls).val (L.extensionFundamental (T := E) ω) =
      Ls.extensionFundamental (T := E) ω at ht
    rw [← hμ, one_smul]
    change (TensorProduct.lid E Ls.coefficientModule)
      ((L.extensionCompare (T := E) Ls).val (L.extensionFundamental (T := E) ω)) = _
    rw [ht]
    exact DFunLike.congr_fun (Ls.extensionFundamental_sameRing) ω
  let I := (d q e j).ker.comap k
  have hDis := (actualNormalizedComponent_smoothComplement_disjoint_conductor q e j).mono_left hs
  have hTop : I = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff]
    apply SetLike.coe_injective
    rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, Scheme.Hom.support_ker,
      (d q e j).isClosedEmbedding.isClosed_range.closure_eq, Closeds.coe_bot]
    exact Set.eq_empty_iff_forall_notMem.mpr
      (fun z hz ↦ Set.disjoint_left.mp hDis ⟨z, rfl⟩ hz)
  have hIdeal : (I.ideal ⟨⊤, isAffineOpen_top (Spec E)⟩).map
      (Scheme.ΓSpecIso E).hom.hom = Ideal.span {(1 : E)} := by
    rw [hTop]
    simp [Ideal.map_top]
  let C : ActualNormalizedCanonicalAffineNodalData q e j F G y :=
    { openSet := U
      point_mem := hyU
      toFrame := kA
      over_original := hA.symm
      toNormalizedFrame := kB
      over_normalized := hB.symm
      ground := al
      over_ground := hg
      generator := 1
      regular := isRegular_one
      trueIdeal := hIdeal
      comparison := β
      comparison_D := hβ }
  exact ⟨C, rfl⟩


set_option maxHeartbeats 1400000 in
-- At each original point choose the comparison on the genuine normalized affine neighborhood.
/-- The normalized component has an actual affine cover of the
descended conductor comparison charts, with unit conductor on every
chart chosen at an original smooth point. -/
theorem exists_actualNormalizedCanonicalAffineNodalData_cover
    [(N e j).IsSeparated]
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
    (G : ∀ y : N e j, ActualRelativeCanonicalModuleFrame (v e j ≫ q) y)
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    ∃ C : ∀ y : N e j, ActualNormalizedCanonicalAffineNodalData q e j F G y,
      iSup (fun y ↦ (C y).openSet.val) = ⊤ ∧
        ∀ y, SmoothAt q (v e j y) → (C y).generator = 1 := by
  classical
  have h (y : N e j) : ∃ C : ActualNormalizedCanonicalAffineNodalData q e j F G y,
      SmoothAt q (v e j y) → C.generator = 1 := by
    by_cases hy : SmoothAt q (v e j y)
    · obtain ⟨C, hc⟩ := exists_actualNormalizedCanonicalAffineNodalData_atSmooth
        q e j F G hNodal y hy
      exact ⟨C, fun _ ↦ hc⟩
    · obtain ⟨C⟩ := exists_actualNormalizedCanonicalAffineNodalData q e j F G hNodal hDim y hy
      exact ⟨C, fun hs ↦ (hy hs).elim⟩
  choose C hC using h
  refine ⟨C, top_unique ?_, hC⟩
  intro y _
  exact Opens.mem_iSup.mpr ⟨y, (C y).point_mem⟩

end WP.AlgebraicGeometry.MarkedCurves
