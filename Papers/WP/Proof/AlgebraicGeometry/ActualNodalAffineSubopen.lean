import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationClopenPowerCover
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalAffineNonvanishingDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedFiniteSupportAffineComplement
import Mathlib.Data.ENat.SuccOrder

/-! Every actual open contained in an affine open of the original
geometric nodal curve is affine. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open Scheme.IdealSheafData WP.Geometry.Prestable
open scoped Function

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem enat_eq_one_of_le_of_pos (a : ℕ∞) (ha : a ≤ 1) (hPos : 0 < a) : a = 1 :=
  le_antisymm ha (Order.one_le_iff_ne_zero.mpr (ne_of_gt hPos))

attribute [local instance] specializationOrder

private theorem properClosedSupport_finite {Y : Scheme.{0}} [IsIntegral Y]
    [IsNoetherian Y] (hDim : topologicalKrullDim Y ≤ 1)
    {Z : Set Y} (hZ : IsClosed Z) (hProper : Z ≠ Set.univ) : Z.Finite := by
  let _ : QuasiSober Z := (Topology.IsClosedEmbedding.subtypeVal hZ).quasiSober
  have hf := NoetherianSpace.finite_coheight_one_of_closure_ne_univ
    (show closure Z ≠ Set.univ by rwa [hZ.closure_eq])
  refine hf.subset fun x hx => ⟨hx, ?_⟩
  have hGeneric : x ≠ genericPoint ↥Y := by
    rintro rfl
    apply hProper
    exact Set.eq_univ_of_univ_subset (by
      rw [← genericPoint_closure ↥Y]
      exact closure_minimal (Set.singleton_subset_iff.mpr hx) hZ)
  have hCo (y : Y) : coheight y ≤ 1 := by
    have h := coheight_le_krullDim y
    rw [← krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := ↥Y))] at h
    exact WithBot.coe_le_coe.mp (h.trans hDim)
  have hlt : x < genericPoint ↥Y := lt_of_le_of_ne (genericPoint_specializes x) hGeneric
  have hPos := coheight_strictAnti hlt ((hCo _).trans_lt (by norm_num : (1 : ℕ∞) < ⊤))
  exact enat_eq_one_of_le_of_pos _ (hCo x) (zero_le.trans_lt hPos)

private theorem properCurve_not_isAffine {K : Type} [Field K] {Y : Scheme.{0}}
    (r : Y ⟶ Spec (CommRingCat.of K)) [IsProper r] (hd : topologicalKrullDim Y = 1) :
    ¬ IsAffine Y := by
  intro h
  let _ := h
  let _ : IsFinite r := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  have hFin := r.finite_preimage_singleton (IsLocalRing.closedPoint K)
  have hAll : r ⁻¹' ({IsLocalRing.closedPoint K} : Set (Spec (CommRingCat.of K))) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    exact Subsingleton.elim _ _
  rw [hAll, Set.finite_univ_iff] at hFin
  let _ : Finite ↥Y := hFin
  let _ : JacobsonSpace ↥Y := LocallyOfFiniteType.jacobsonSpace r
  let _ : DiscreteTopology ↥Y := inferInstance
  have h₀ := topologicalKrullDim_zero_of_discreteTopology ↥Y
  rw [hd] at h₀
  exact (show ¬ (1 : WithBot ℕ∞) ≤ 0 by decide) h₀

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
  {X : Scheme.{0}} [IsNoetherian X] [X.IsSeparated] [IsReduced X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)

private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev π := actualNormalizationComponentι q e
private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))

set_option maxHeartbeats 2800000 in
-- Pass through the actual normalization, where each component misses a finite closed set.
include hNodal hDim e in
/-- All actual opens contained in an affine open of the original
geometric nodal curve are affine. -/
theorem actualNodal_subopen_of_affine_isAffine {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : V ≤ U) : IsAffineOpen V := by
  apply actualNodal_open_isAffine_of_normalizationPreimage q hNodal hDim e V
  let T := f (X := X) ⁻¹ᵁ V
  let W (j : Fin (n + 1)) := π q e j ''ᵁ (π q e j ⁻¹ᵁ T)
  have hW (j : Fin (n + 1)) : W j = (π q e j).opensRange ⊓ T :=
    (π q e j).image_preimage_eq_opensRange_inf T
  have hTop : T = ⨆ j, W j := by
    simp only [hW, ← iSup_inf_eq, actualNormalizationComponentι_iSup_opensRange, top_inf_eq]
  change IsAffineOpen T
  rw [hTop]
  apply IsAffineOpen.iSup_of_disjoint
  · intro j
    apply IsAffineOpen.image_of_isOpenImmersion
    let A := actualReducedCurveComponent (e j)
    let i := actualReducedCurveComponentι (e j)
    let ν := actualIntegralSchemeNormalizationMap A
    let r := (ν ≫ i) ≫ q
    let Y := N e j
    let S := π q e j ⁻¹ᵁ T
    change IsAffineOpen S
    let _ : IsFinite ν := actualIntegralSchemeNormalizationMap_finite (i ≫ q)
    let _ : IsProper r := inferInstance
    let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian r
    let _ : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace r
    let _ : IsNoetherian Y := ⟨⟩
    have hI : Set.range i ∈ irreducibleComponents X := by
      rw [show i = actualReducedCurveComponentι (e j) from rfl,
        actualReducedCurveComponentι, range_subschemeι]
      exact (e j).property
    have hAd := actualNodal_closedComponent_dimension_eq_one q hNodal i hI
    have hY := actualIntegralCurveNormalization_dimension_eq_one (i ≫ q) hAd
    have he : S = (ν ≫ i) ⁻¹ᵁ V := by
      change (π q e j ≫ f (X := X)) ⁻¹ᵁ V = _
      rw [actualNormalizationComponentι_comp_normalization]
    have hProper : S ≠ ⊤ := by
      intro h
      have hFull : (ν ≫ i) ⁻¹ᵁ U = ⊤ := by
        apply eq_top_iff.mpr
        exact h ▸ (he.symm ▸ (ν ≫ i).preimage_mono hV)
      have hN := hU.preimage (ν ≫ i)
      rw [hFull] at hN
      let _ : IsAffine (⊤ : Y.Opens).toScheme := hN
      exact properCurve_not_isAffine r hY (IsAffine.of_isIso (Y.topIso).inv)
    by_cases hEmpty : S = ⊥
    · rw [hEmpty]
      exact isAffineOpen_bot _
    let Z := (vanishingIdeal (⟨(S : Set Y)ᶜ, S.isOpen.isClosed_compl⟩ : Closeds Y))
    let δ := Z.subschemeι
    have hδ : Set.range δ = (S : Set Y)ᶜ := Z.range_subschemeι
    have hF : ((S : Set Y)ᶜ).Finite :=
      properClosedSupport_finite hY.le S.isOpen.isClosed_compl (by
        intro he
        apply hEmpty
        exact SetLike.coe_injective (by rw [← compl_compl (S : Set Y), he, Set.compl_univ]; rfl))
    let _ : Finite (Set.range δ) := hδ.symm ▸ hF
    have hInj : Function.Injective (Set.rangeFactorization δ) :=
      fun _ _ h => δ.isClosedEmbedding.injective (congrArg (fun z : Set.range δ => z.val) h)
    let _ : Finite ↥Z.subscheme := Finite.of_injective _ hInj
    let _ : Nonempty ↥Z.subscheme := by
      by_contra h
      let _ : IsEmpty ↥Z.subscheme := not_nonempty_iff.mp h
      apply hProper
      apply SetLike.coe_injective
      rw [← compl_compl (S : Set Y), ← hδ, Set.range_eq_empty, Set.compl_empty]
      rfl
    have h := actualNodalNormalizedComponent_finiteClosedSupport_complement_isAffine
      q hNodal i hI δ
    convert h using 1
    apply SetLike.coe_injective
    change (S : Set Y) = (Set.range δ)ᶜ
    rw [hδ, compl_compl]
  · intro i j hij
    change Disjoint (W i) (W j)
    rw [hW, hW]
    exact (actualNormalizationComponentι_pairwise_disjoint q e hij).mono inf_le_left inf_le_left

end WP.AlgebraicGeometry.MarkedCurves
