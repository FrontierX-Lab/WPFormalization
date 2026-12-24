import Papers.WP.Proof.AlgebraicGeometry.ActualStableNormalizedMarkingCartierPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualSectionIdealComplement
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationClopenPowerCover

/-! The actual canonical line enters its logarithmic twist, and its
pullback to each normalized component is invertible on an original dense open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.Pullback WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

section OriginalInclusion

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
  (M : F.prestable.curve.Modules)

private abbrev X := F.prestable.curve
private abbrev σ := (actualStableMarkingDivisorIdeal F).subschemeι

/-- Precomposition with the actual marking ideal inclusion gives the
whole original morphism from a module into its logarithmic twist. -/
def actualStableMarkedLogarithmicTwist_inclusion :
    M ⟶ actualStableMarkedLogarithmicTwist F M :=
  (homUnitIso (X F) M).inv ≫ mapHom (X F) (unit (X F)) M (inclusion (σ F)) (𝟙 M)

set_option maxHeartbeats 1250000 in
-- Apply naturality of the actual internal Hom comparison to the divisor inclusion.
/-- The actual canonical inclusion is invertible after pullback into the
complement of the entire original ordered marking divisor. -/
theorem actualStableMarkedLogarithmicTwist_inclusion_pullback_isIso_off_marks
    {Y : Scheme.{0}} (f : Y ⟶ X F) (hf : Disjoint (Set.range f) (Set.range (σ F))) :
    IsIso ((Scheme.Modules.pullback f).map (actualStableMarkedLogarithmicTwist_inclusion F M)) := by
  let P := Scheme.Modules.pullback f
  let I := actualStableMarkingIdealModule F
  let i := inclusion (σ F)
  let c := comparison f I M
  let b := comparison f (unit (X F)) M
  let _ : IsIso c := actualStableMarkedLogarithmicTwist_homComparison_isIso_over_any_base F f M
  let _ : IsIso (P.map i) := actualSectionIdeal_pullbackInclusion_off_range_isIso (σ F) f hf
  let _ : IsIso b := comparison_unit_isIso f M
  have h : IsIso (P.map (actualStableMarkedLogarithmicTwist_inclusion F M) ≫ c) := by
    rw [actualStableMarkedLogarithmicTwist_inclusion, Functor.map_comp, Category.assoc,
      show c = comparison f I M from rfl, comparison_naturality f (unit (X F)) M, P.map_id]
    change IsIso (_ ≫ b ≫ (homIso Y (asIso (P.map i)).symm (Iso.refl _)).hom)
    infer_instance
  exact IsIso.of_isIso_comp_right _ c

end OriginalInclusion

section NormalizedComplement

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {g n m : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g n)
  [IsReduced F.prestable.curve] [IsNoetherian F.prestable.curve]
  (e : Fin (m + 1) ≃ IrreducibleComponent F.prestable.curve)

private abbrev q := F.prestable.projection
private instance : IsProper (q F) := F.prestable.proper
private abbrev N (j : Fin (m + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev v (j : Fin (m + 1)) :=
  Sigma.ι (N F e) j ≫ actualReducedCurveComponentNormalizationMap e
private abbrev ν (j : Fin (m + 1)) :=
  actualNormalizationComponentι (q F) e j ≫
    (actualGenericStalkCoproductMap F.prestable.curve).fromNormalization

set_option maxHeartbeats 2300000 in
-- Use a nonzero Cartier equation from the actual normalized marking ideal.
/-- On each genuine integral normalized component, the pulled canonical
inclusion becomes an isomorphism on a dense original open. -/
theorem exists_actualStableNormalizedDenseOpen_logarithmicInclusion_isIso
    (M : F.prestable.curve.Modules) (j : Fin (m + 1))
    (hNodal : AtWorstNodal (q F)) (hDim : topologicalKrullDim F.prestable.curve ≤ 1) :
    ∃ W : (N F e j).Opens, Dense (W : Set (N F e j)) ∧
      IsIso ((Scheme.Modules.pullback (W.ι ≫ ν F e j)).map
        (actualStableMarkedLogarithmicTwist_inclusion F M)) := by
  let I := actualStableMarkingDivisorIdeal F
  let J := I.comap (v F e j)
  obtain ⟨U, r, hx, hGen, hReg⟩ := actualStableNormalizedMarkingIdeal_effectiveCartier F e j
    hNodal hDim (genericPoint (N F e j))
  let _ : Nonempty U.val := ⟨⟨_, hx⟩⟩
  have hr : r ≠ 0 := by
    intro h
    have hOne : (1 : Γ(N F e j, U.val)) * r = 0 := by rw [h, mul_zero]
    exact one_ne_zero (hReg 1 hOne)
  let W := (N F e j).basicOpen r
  have hW : Set.Nonempty (W : Set (N F e j)) := (Opens.ne_bot_iff_nonempty _).mp
    (fun h => hr ((AlgebraicGeometry.basicOpen_eq_bot_iff r).mp h))
  have hMap : v F e j = ν F e j := by
    rw [ν, actualNormalizationComponentι_comp_normalization]
    exact Sigma.ι_comp_desc _ _
  refine ⟨W, W.isOpen.dense hW, ?_⟩
  rw [← hMap]
  apply actualStableMarkedLogarithmicTwist_inclusion_pullback_isIso_off_marks F M
  apply Set.disjoint_left.mpr
  rintro y ⟨z, hzy⟩ hy
  let x : N F e j := W.ι z
  have hxy : v F e j x = y := hzy
  have hx : x ∈ W := z.property
  have hI : v F e j x ∈ I.support := by
    rw [hxy]
    change y ∈ (I.support : Set (X F))
    exact I.range_subschemeι ▸ (show y ∈ Set.range I.subschemeι from hy)
  have hJ : x ∈ J.support := by
    change x ∈ (I.comap (v F e j)).support
    rw [Scheme.IdealSheafData.support_comap]
    exact hI
  have hZero := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := J) (U := U)
    ((N F e j).basicOpen_le r hx)).mp hJ
  change x ∈ (N F e j).zeroLocus (U := U.val) (J.ideal U) at hZero
  change J.ideal U = Ideal.span {r} at hGen
  rw [hGen, (N F e j).mem_zeroLocus_iff] at hZero
  exact hZero r (Ideal.mem_span_singleton_self r) hx

end NormalizedComplement

end WP.AlgebraicGeometry.MarkedCurves
