import Papers.WP.Proof.AlgebraicGeometry.ProjectiveCurveDimensionAndPresentation
import Papers.WP.Proof.Geometry.Node.ProjectiveLineIntegral
import Papers.WP.Proof.Geometry.Node.ProjectiveLineSchemeThreePointRigidity
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.Topology.KrullDimension

/-! A proper nonconstant map of an integral curve to the actual projective
line is finite flat. An actual fibre isomorphic to the field suffices to show
that the map is an isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveBranchCover

namespace WP.AlgebraicGeometry.MarkedCurves

attribute [local instance] specializationOrder

private theorem curve_coheight_le_one {X : Scheme.{0}}
    (hDim : topologicalKrullDim X ≤ 1) (x : X) : coheight x ≤ 1 := by
  have h := coheight_le_krullDim x
  rw [← krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := ↥X))] at h
  exact WithBot.coe_le_coe.mp (h.trans hDim)

private theorem curve_coheight_eq_one_of_not_generic {X : Scheme.{0}} [IrreducibleSpace ↥X]
    (hDim : topologicalKrullDim X ≤ 1) {x : X} (hx : x ≠ genericPoint ↥X) : coheight x = 1 := by
  have hLt : x < genericPoint ↥X := lt_of_le_of_ne (genericPoint_specializes x) hx
  have hpos := coheight_strictAnti hLt
    ((curve_coheight_le_one hDim _).trans_lt (by norm_num : (1 : ℕ∞) < ⊤))
  exact le_antisymm (curve_coheight_le_one hDim x)
    (Order.one_le_iff_pos.mpr (zero_le.trans_lt hpos))

private theorem curve_isClosed_singleton_of_not_generic {X : Scheme.{0}} [IrreducibleSpace ↥X]
    (hDim : topologicalKrullDim X ≤ 1) {x : X} (hx : x ≠ genericPoint ↥X) :
    IsClosed ({x} : Set X) := by
  apply closure_eq_iff_isClosed.mp
  apply Set.Subset.antisymm _ subset_closure
  intro y hy
  have hyx : y ≤ x := specializes_iff_mem_closure.mpr hy
  have hEqual : y = x := by
    by_contra h
    have hl := coheight_strictAnti (lt_of_le_of_ne hyx h)
      ((curve_coheight_le_one hDim x).trans_lt (by norm_num : (1 : ℕ∞) < ⊤))
    rw [curve_coheight_eq_one_of_not_generic hDim hx] at hl
    exact (not_lt_of_ge (curve_coheight_le_one hDim y)) hl
  exact Set.mem_singleton_iff.mpr hEqual

private theorem finite_closed_proper_subset_of_integralCurve {X : Scheme.{0}}
    [IrreducibleSpace ↥X] [NoetherianSpace ↥X] (hDim : topologicalKrullDim X ≤ 1)
    {Z : Set X} (hClosed : IsClosed Z) (hProper : Z ≠ Set.univ) : Z.Finite := by
  let : QuasiSober Z := (Topology.IsClosedEmbedding.subtypeVal hClosed).quasiSober
  have hf := NoetherianSpace.finite_coheight_one_of_closure_ne_univ
    (show closure Z ≠ Set.univ by rwa [hClosed.closure_eq])
  refine hf.subset fun x hx => ⟨hx, curve_coheight_eq_one_of_not_generic hDim ?_⟩
  rintro rfl
  apply hProper
  exact Set.eq_univ_of_univ_subset (by
    rw [← genericPoint_closure ↥X]
    exact closure_minimal (Set.singleton_subset_iff.mpr hx) hClosed)

/-- A dominant proper map of integral curves is finite. -/
theorem actualIntegralCurve_properDominant_isFinite {X Y : Scheme.{0}}
    [IsIntegral X] [IsIntegral Y] [NoetherianSpace ↥X] (f : X ⟶ Y)
    [IsProper f] [IsDominant f] (hX : topologicalKrullDim X ≤ 1)
    (hY : topologicalKrullDim Y ≤ 1) (hYnontrivial : Nontrivial ↥Y) : IsFinite f := by
  let : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f fun y => by
    by_cases h : y = genericPoint ↥Y
    · refine (Set.finite_singleton (genericPoint ↥X)).subset fun x hx => ?_
      by_contra hn
      have hGeneric : f x = genericPoint ↥Y := hx.trans h
      have hcx := f.isClosedMap {x} (curve_isClosed_singleton_of_not_generic hX hn)
      rw [Set.image_singleton, hGeneric] at hcx
      have heq : ({genericPoint ↥Y} : Set Y) = Set.univ := by
        rw [← genericPoint_closure ↥Y, hcx.closure_eq]
      obtain ⟨u, v, huv⟩ := exists_pair_ne Y
      exact huv ((Set.mem_singleton_iff.mp (heq.symm ▸ Set.mem_univ u)).trans
        (Set.mem_singleton_iff.mp (heq.symm ▸ Set.mem_univ v)).symm)
    · have hClosed := curve_isClosed_singleton_of_not_generic hY h
      apply finite_closed_proper_subset_of_integralCurve hX (hClosed.preimage f.continuous)
      intro heq
      let : Surjective f :=
        surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
      obtain ⟨x, hx⟩ := f.surjective (genericPoint ↥Y)
      have hm : x ∈ f ⁻¹' ({y} : Set Y) := heq.symm ▸ Set.mem_univ x
      exact h ((Set.mem_singleton_iff.mp hm).symm.trans hx)
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

/-- A nonconstant proper morphism from an integral scheme to an integral
scheme of dimension at most one is dominant. -/
theorem actualIntegralCurve_properNonconstant_isDominant {X Y : Scheme.{0}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsProper f]
    (hY : topologicalKrullDim Y ≤ 1) {x x' : X} (hne : f x ≠ f x') :
    IsDominant f := by
  constructor
  rw [denseRange_iff_closure_range, f.isClosedMap.isClosed_range.closure_eq]
  have hIrr : IsIrreducible (Set.range f) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ X).image f f.continuous.continuousOn
  by_contra h
  have hg := hIrr.isGenericPoint_genericPoint f.isClosedMap.isClosed_range
  have hGeneric : hIrr.genericPoint ≠ genericPoint ↥Y := by
    intro hh
    exact h (hg.symm.trans (by rw [hh, genericPoint_closure]))
  have hSingleton := curve_isClosed_singleton_of_not_generic hY hGeneric
  have hRange : Set.range f = {hIrr.genericPoint} := hg.symm.trans hSingleton.closure_eq
  apply hne
  have hleft : f x ∈ ({hIrr.genericPoint} : Set Y) := hRange ▸ Set.mem_range_self x
  have hright : f x' ∈ ({hIrr.genericPoint} : Set Y) := hRange ▸ Set.mem_range_self x'
  exact (Set.mem_singleton_iff.mp hleft).trans (Set.mem_singleton_iff.mp hright).symm

private theorem flat_of_integral_surjective_to_polynomial (K : Type) [Field K]
    {X : Scheme.{0}} [IsIntegral X] [IsAffine X]
    (f : X ⟶ Spec (CommRingCat.of (Polynomial K))) [Surjective f] [QuasiCompact f] :
    Flat f := by
  let R := CommRingCat.of (Polynomial K)
  let S := Γ(X, ⊤)
  let φ : R ⟶ S := (Scheme.ΓSpecIso R).inv ≫ f.appTop
  let : IsDomain S := inferInstanceAs (IsDomain Γ(X, ⊤))
  let : IsSchemeTheoreticallyDominant f := IsSchemeTheoreticallyDominant.of_isDominant f
  have hinj : Function.Injective φ.hom :=
    (f.app_injective ⊤).comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).injective
  let : Algebra (Polynomial K) S := φ.hom.toAlgebra
  let : Module.IsTorsionFree (Polynomial K) S :=
    (Module.isTorsionFree_iff_algebraMap_injective).mpr hinj
  have hFlat : φ.hom.Flat := by
    rw [← RingHom.algebraMap_toAlgebra φ.hom, RingHom.flat_algebraMap_iff]
    infer_instance
  apply (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mpr
  exact ((HasRingHomProperty.isLocal_ringHomProperty @Flat).respectsIso.cancel_left_isIso
    (Scheme.ΓSpecIso R).inv f.appTop).mp hFlat

private def actualProjectiveLinePolynomialCover (K : Type) [Field K] :
    (projectiveLine K).OpenCover where
  I₀ := Bool
  X _ := Spec (CommRingCat.of (Polynomial K))
  f b := if b then alternateChartEmbedding K else lineChartEmbedding K
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, ?_⟩
    · intro y
      rcases line_affineChart_cover K y with ⟨z, hz⟩ | ⟨z, hz⟩
      · exact ⟨false, z, hz⟩
      · exact ⟨true, z, hz⟩
    · intro b
      cases b
      · exact lineChartEmbedding_isOpenImmersion K
      · exact alternateChart_open K

/-- A finite surjective morphism from an integral scheme to the original
projective line is flat, by torsion-freeness on its two polynomial charts. -/
theorem actualProjectiveLine_finiteSurjective_isFlat (K : Type) [Field K]
    {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ projectiveLine K)
    [IsFinite f] [Surjective f] : Flat f := by
  let U := actualProjectiveLinePolynomialCover K
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @Flat) U).mpr
  intro b
  let j := U.f b
  let g := pullback.snd f j
  change Flat g
  let : IsAffine (U.X b) := by
    change IsAffine (Spec (CommRingCat.of (Polynomial K)))
    infer_instance
  let : IsAffine (pullback f j) := isAffine_of_isAffineHom g
  let z : U.X b := (⊥ : PrimeSpectrum (Polynomial K))
  let : Nonempty ↥(pullback f j) := ⟨(g.surjective z).choose⟩
  let : IsIntegral (pullback f j) := isIntegral_of_isOpenImmersion (pullback.fst f j)
  exact flat_of_integral_surjective_to_polynomial K g

/-- A nonconstant proper map from an integral curve to the actual projective
line is an isomorphism if one of its field-valued fibres is an isomorphism. -/
theorem actualIntegralCurve_toProjectiveLine_isIso_of_fibre (K L : Type) [Field K] [Field L]
    {X : Scheme.{0}} [IsIntegral X] [NoetherianSpace ↥X]
    (f : X ⟶ projectiveLine K) [IsProper f]
    (hX : topologicalKrullDim X ≤ 1) {x x' : X} (hne : f x ≠ f x')
    (s : Spec (CommRingCat.of L) ⟶ projectiveLine K)
    [IsIso (pullback.snd f s)] : IsIso f := by
  let : IsIntegral (projectiveLine K) :=
    WP.Geometry.ProjectiveLineGeometry.projectiveLine_integral K
  have hY := (WP.AlgebraicGeometry.CurveGenus.line_dimension K).le
  let : IsDominant f := actualIntegralCurve_properNonconstant_isDominant f hY hne
  let : IsFinite f :=
    actualIntegralCurve_properDominant_isFinite f hX hY ⟨f x, f x', hne⟩
  let : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  let : Flat f := actualProjectiveLine_finiteSurjective_isFlat K f
  let : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsLocallyNoetherian (projectiveLine K) :=
    LocallyOfFiniteType.isLocallyNoetherian (lineStructureMorphism K)
  let point := IsLocalRing.closedPoint L
  have atPoint : f.finrank (s point) = 1 := by
    rw [← Scheme.Hom.finrank_pullback_snd f s, (pullback.snd f s).finrank_eq_one_of_isIso]
    rfl
  apply f.isIso_iff_finrank_eq.mpr
  funext y
  exact (f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace y (s point)).trans atPoint

end WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.MarkedCurves

/-- An actual nonconstant proper map from an integral Noetherian curve is finite.
The target may be the literal base change of an original proper relative line. -/
theorem actualIntegralCurve_properNonconstant_isFinite {X Y : Scheme.{0}}
    [IsIntegral X] [NoetherianSpace ↥X] (f : X ⟶ Y) [IsProper f]
    (hX : topologicalKrullDim X ≤ 1) {x x' : X} (hne : f x ≠ f x') : IsFinite f := by
  let : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f fun y => by
    by_cases h : IsClosed ({y} : Set Y)
    · apply finite_closed_proper_subset_of_integralCurve hX (h.preimage f.continuous)
      intro hh
      apply hne
      have hx : x ∈ f ⁻¹' ({y} : Set Y) := hh.symm ▸ Set.mem_univ x
      have hx' : x' ∈ f ⁻¹' ({y} : Set Y) := hh.symm ▸ Set.mem_univ x'
      exact (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hx').symm
    · apply (Set.finite_singleton (genericPoint ↥X)).subset
      intro a ha
      by_contra hn
      have hNotGeneric : a ≠ genericPoint ↥X := fun heq => hn (Set.mem_singleton_iff.mpr heq)
      have ha' : f a = y := Set.mem_singleton_iff.mp ha
      have hImage := f.isClosedMap {a} (curve_isClosed_singleton_of_not_generic hX hNotGeneric)
      rw [Set.image_singleton, ha'] at hImage
      exact h hImage
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end WP.AlgebraicGeometry.MarkedCurves
