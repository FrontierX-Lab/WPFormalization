import Papers.WP.Proof.AlgebraicGeometry.ActualNodalClosedComponentNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedConductorPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealRankOneNeighbourhood
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! The true normalized conductor restricts to an effective Cartier
divisor on each original normalized component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem finiteClosedImmersion_genericPoint_notMem_range
    {K : Type} [Field K] {D N : Scheme.{0}} [IsIntegral N]
    (q : N ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] (d : D ⟶ N)
    [IsClosedImmersion d] [Finite ↥D] (hDim : topologicalKrullDim N = 1) :
    genericPoint N ∉ Set.range d := by
  rintro ⟨z, hz⟩
  let _ : JacobsonSpace ↥D := LocallyOfFiniteType.jacobsonSpace (d ≫ q)
  let _ : DiscreteTopology ↥D := inferInstance
  have hc : IsClosed ({genericPoint N} : Set N) := by
    rw [← hz, ← Set.image_singleton]
    exact d.isClosedMap _ (isClosed_discrete _)
  have hAll : ({genericPoint N} : Set N) = Set.univ :=
    hc.closure_eq.symm.trans (genericPoint_spec N).def
  let _ : Subsingleton ↥N := ⟨fun x y ↦ by
    have hx : x = genericPoint N := Set.mem_singleton_iff.mp (hAll ▸ Set.mem_univ x)
    have hy : y = genericPoint N := Set.mem_singleton_iff.mp (hAll ▸ Set.mem_univ y)
    exact hx.trans hy.symm⟩
  let _ : DiscreteTopology ↥N := inferInstance
  have h := topologicalKrullDim_zero_of_discreteTopology ↥N
  rw [hDim] at h
  norm_num at h

private theorem regularPrincipal_of_linearEquiv_ring {A : Type} [CommRing A] [IsDomain A]
    (I : Ideal A) (e : I ≃ₗ[A] A) :
    ∃ a : A, I = Ideal.span {a} ∧ a ∈ nonZeroDivisorsRight A := by
  let a := (e.symm 1).val
  have ha : a ∈ I := (e.symm 1).property
  refine ⟨a, le_antisymm ?_ (I.span_singleton_le_iff_mem.mpr ha), ?_⟩
  · intro b hb
    let bI : I := ⟨b, hb⟩
    apply Ideal.mem_span_singleton.mpr
    refine ⟨e bI, ?_⟩
    have h := e.symm.map_smul (e bI) 1
    rw [smul_eq_mul, mul_one, e.symm_apply_apply] at h
    exact (congrArg Subtype.val h).trans
      (by simp only [a, Submodule.coe_smul, smul_eq_mul, mul_comm])
  · have ha₀ : a ≠ 0 := by
      intro h
      have h' : e.symm 1 = 0 := Subtype.ext h
      exact one_ne_zero (e.symm.injective (h'.trans (e.symm.map_zero).symm))
    exact (mem_nonZeroDivisorsRight_iff A).mpr fun t ht ↦ (mul_eq_zero.mp ht).resolve_right ha₀

set_option maxHeartbeats 1900000 in
-- Use the existing native ideal rank-one spreading on one actual normal affine open.
/-- A finite closed subscheme of an integral curve with local
normal affine charts is effective Cartier on the actual original curve. -/
theorem actualFiniteClosedCurveIdeal_effectiveCartier_of_normal_affine_cover
    {K : Type} [Field K] {D N : Scheme.{0}} [IsIntegral N]
    (q : N ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] (d : D ⟶ N)
    [IsClosedImmersion d] [Finite ↥D] (hDim : topologicalKrullDim N = 1)
    (hNormal : ∀ x : N, ∃ U : N.affineOpens, x ∈ U.val ∧ IsIntegrallyClosed Γ(N, U.val)) (x : N) :
    ∃ (V : N.affineOpens) (a : Γ(N, V.val)),
      x ∈ V.val ∧ d.ker.ideal V = Ideal.span {a} ∧ a ∈ nonZeroDivisorsRight Γ(N, V.val) := by
  let _ : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian q
  obtain ⟨U, hx, hNormalU⟩ := hNormal x
  let A := Γ(N, U.val)
  let _ : Nonempty U.val := ⟨⟨x, hx⟩⟩
  let _ : IsDomain A := inferInstanceAs (IsDomain Γ(N, U.val))
  let _ : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian U
  let _ : IsIntegrallyClosed A := hNormalU
  let _ : Ring.KrullDimLE 1 A := by
    rw [Ring.krullDimLE_iff, Nat.cast_one, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A]
    change topologicalKrullDim (Spec A) ≤ 1
    rw [← IsHomeomorph.topologicalKrullDim_eq _ U.property.isoSpec.hom.homeomorph.isHomeomorph]
    exact (topologicalKrullDim_subspace_le N U.val).trans hDim.le
  let _ : Ring.DimensionLEOne A := ⟨fun {_} h₁ h₂ ↦ h₂.isMaximal_of_ne_bot h₁⟩
  let _ : IsDedekindDomain A := (isDedekindDomain_iff A (FractionRing A)).mpr
    ⟨inferInstance, inferInstance, inferInstance,
      fun {_} ↦ (isIntegrallyClosed_iff _).mp inferInstance⟩
  let I := d.ker.ideal U
  have hI : I ≠ ⊥ := by
    intro h
    have hg : genericPoint N ∈ U.val :=
      ((genericPoint_spec N).mem_open_set_iff U.val.isOpen).mpr ⟨x, Set.mem_univ x, hx⟩
    have hSupp : genericPoint N ∈ d.ker.support := by
      apply (Scheme.IdealSheafData.mem_support_iff_of_mem hg).mpr
      change genericPoint N ∈ N.zeroLocus (U := U.val) I
      rw [h, N.mem_zeroLocus_iff]
      intro f hf
      have hf₀ : f = 0 := Ideal.mem_bot.mp hf
      rw [hf₀, N.basicOpen_zero]
      exact fun h ↦ Opens.mem_bot.mp h
    have hR : (d.ker.support : Set N) = Set.range d := by
      rw [Scheme.Hom.support_ker, d.isClosedEmbedding.isClosed_range.closure_eq]
    exact finiteClosedImmersion_genericPoint_notMem_range q d hDim (hR ▸ hSupp)
  have hRange : x ∈ Set.range U.property.fromSpec := by rw [U.property.range_fromSpec]; exact hx
  obtain ⟨u, hu⟩ := hRange
  let P := Localization.AtPrime u.asIdeal
  let _ : IsDedekindDomain P :=
    IsLocalization.isDedekindDomain A u.asIdeal.primeCompl_le_nonZeroDivisors P
  obtain ⟨r, hr⟩ : (I.map (algebraMap A P)).IsPrincipal := inferInstance
  have hr₀ : r ≠ 0 := by
    intro h
    have hMap : I.map (algebraMap A P) = ⊥ := calc
      _ = Ideal.span ({r} : Set P) := hr
      _ = Ideal.span ({0} : Set P) := congrArg (fun a : P ↦ Ideal.span {a}) h
      _ = ⊥ := Ideal.span_singleton_zero
    exact hI ((Ideal.map_eq_bot_iff_of_injective
      (IsLocalization.injective P u.asIdeal.primeCompl_le_nonZeroDivisors)).mp hMap)
  have hrReg : r ∈ nonZeroDivisorsRight P :=
    (mem_nonZeroDivisorsRight_iff P).mpr fun t ht ↦ (mul_eq_zero.mp ht).resolve_right hr₀
  obtain ⟨V, _, hxV, ⟨e⟩⟩ := actualIdealRankOne_neighbourhoodOfStalk d.ker U u r hr hrReg
  rw [hu] at hxV
  let _ : Nonempty V.val := ⟨⟨x, hxV⟩⟩
  obtain ⟨a, ha, haReg⟩ := regularPrincipal_of_linearEquiv_ring (d.ker.ideal V) e
  exact ⟨V, a, hxV, ha, haReg⟩

section

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] {n : ℕ}
  (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))

private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev u :=
  pullback.fst (f (X := X)) (actualNodalSingularι q) ≫
  (actualGenericStalkNormalization_componentsIso e q).hom

/-- The actual normalized conductor restricted to one original normalized component. -/
abbrev actualNormalizedComponentConductor :=
  pullback (Sigma.ι (N e) j) (u q e)

/-- Its genuine closed immersion into that same original normalized component. -/
abbrev actualNormalizedComponentConductorι : actualNormalizedComponentConductor q e j ⟶ N e j :=
  pullback.fst (Sigma.ι (N e) j) (u q e)

omit [IsAlgClosed K] in
/-- The actual component conductor remains reduced. -/
theorem actualNormalizedComponentConductor_isReduced (hNodal : AtWorstNodal q) :
    IsReduced (actualNormalizedComponentConductor q e j) := by
  let _ : IsReduced (actualNodalNormalizedConductor q) :=
    actualNodalNormalizedConductor_isReduced q hNodal
  exact isReduced_of_isOpenImmersion (pullback.snd (Sigma.ι (N e) j) (u q e))

omit [IsAlgClosed K] in
/-- The component conductor has finitely many of the genuine original
normalized branches. -/
theorem actualNormalizedComponentConductor_finite (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1) : Finite ↥(actualNormalizedComponentConductor q e j) := by
  let b := pullback.snd (Sigma.ι (N e) j) (u q e)
  let _ : Finite ↥(actualNodalNormalizedConductor q) :=
    actualNodalNormalizedConductor_finite q e hNodal hDim
  exact Finite.of_injective b b.isOpenEmbedding.injective

omit [IsAlgClosed K] in
/-- The closed branch locus on a normalized component is the actual
inverse image of the conductor in the normalized coproduct. -/
theorem actualNormalizedComponentConductorι_range :
    Set.range (actualNormalizedComponentConductorι q e j) =
      Sigma.ι (N e) j ⁻¹' Set.range (u q e) := by
  let a := Sigma.ι (N e) j
  ext x
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨pullback.snd a (u q e) y, ?_⟩
    have h : u q e (pullback.snd a (u q e) y) = a (pullback.fst a (u q e) y) :=
      congrArg (fun t : actualNormalizedComponentConductor q e j ⟶ ∐ N e ↦ t y)
        pullback.condition.symm
    exact h.trans (congrArg a hy)
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, _⟩ :=
      Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback a (u q e)) x y hy.symm
    exact ⟨z, hz⟩

set_option maxHeartbeats 1800000 in
-- Keep the Cartier equations on the true Cartesian conductor of the given component.
/-- The ideal of the actual reduced branch scheme is locally generated
by a non-zero-divisor on each original normalized component. -/
theorem actualNormalizedComponentConductor_effectiveCartier
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) (x : N e j) :
    ∃ (V : (N e j).affineOpens) (a : Γ(N e j, V.val)),
      x ∈ V.val ∧ (actualNormalizedComponentConductorι q e j).ker.ideal V = Ideal.span {a} ∧
        a ∈ nonZeroDivisorsRight Γ(N e j, V.val) := by
  let A := actualReducedCurveComponent (e j)
  let i := actualReducedCurveComponentι (e j)
  let ν := actualIntegralSchemeNormalizationMap A
  let r := i ≫ q
  have hi : Set.range i = (e j).val := by
    change Set.range (actualReducedCurveComponentι (e j)) = _
    rw [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    rfl
  have hA : topologicalKrullDim A = 1 :=
    actualNodal_closedComponent_dimension_eq_one q hNodal i (hi.symm ▸ (e j).property)
  let _ : IsFinite ν := actualIntegralSchemeNormalizationMap_finite r
  have hN : topologicalKrullDim (N e j) = 1 :=
    actualIntegralCurveNormalization_dimension_eq_one r hA
  let D := actualNormalizedComponentConductor q e j
  let d := actualNormalizedComponentConductorι q e j
  let _ : IsClosedImmersion (u q e) := inferInstance
  let _ : IsClosedImmersion d := inferInstanceAs
    (IsClosedImmersion (pullback.fst (Sigma.ι (N e) j) (u q e)))
  let _ : Finite ↥D := actualNormalizedComponentConductor_finite q e j hNodal hDim
  apply actualFiniteClosedCurveIdeal_effectiveCartier_of_normal_affine_cover (ν ≫ r) d hN _ x
  intro y
  obtain ⟨U, hU, hy, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : A.Opens)) (x := ν y) (by simp)
  let _ : Nonempty U := ⟨⟨ν y, hy⟩⟩
  let B := Γ(A, U)
  let _ : IsFractionRing B A.functionField := functionField_isFractionRing_of_isAffineOpen A U hU
  let _ : IsIntegrallyClosed (integralClosure B A.functionField) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension A.functionField
  exact ⟨⟨ν ⁻¹ᵁ U, hU.preimage ν⟩, hy, IsIntegrallyClosed.of_equiv
    (actualIntegralSchemeNormalization_affineSectionsIso A U hU).symm.commRingCatIsoToRingEquiv⟩

end

end WP.AlgebraicGeometry.MarkedCurves
