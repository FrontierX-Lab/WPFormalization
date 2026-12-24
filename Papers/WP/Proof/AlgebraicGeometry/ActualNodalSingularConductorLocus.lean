import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentSmoothPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothAtEtaleDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothCurveStalk
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedSchemeRationalPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedImmersionRange
import Papers.WP.Proof.Geometry.Node.ProjectiveNodeGrading

/-! The actual singular conductor candidate of a genuine nodal field
curve is the finite reduced closed set of its actual nonsmooth points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Polynomial TopologicalSpace Topology Order
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem nodeOriginStalkX_ne_zero (K : Type) [Field K] :
    algebraMap (CoordinateRing K) (Localization.AtPrime (nodeOrigin K).asIdeal) (xClass K) ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := (IsLocalization.map_eq_zero_iff (nodeOrigin K).asIdeal.primeCompl
    (Localization.AtPrime (nodeOrigin K).asIdeal) _).mp h
  have hpol := congrArg (leftBranch K) ha
  rw [map_mul, leftBranch_xClass, map_zero] at hpol
  have hzero : leftBranch K a = 0 := (mul_eq_zero.mp hpol).resolve_right X_ne_zero
  apply a.property
  change nodeResidue K a = 0
  change atOrigin K (leftBranch K a) = 0
  rw [hzero, map_zero]

private theorem nodeOriginStalkY_ne_zero (K : Type) [Field K] :
    algebraMap (CoordinateRing K) (Localization.AtPrime (nodeOrigin K).asIdeal) (yClass K) ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := (IsLocalization.map_eq_zero_iff (nodeOrigin K).asIdeal.primeCompl
    (Localization.AtPrime (nodeOrigin K).asIdeal) _).mp h
  have hpol := congrArg (rightBranch K) ha
  rw [map_mul, rightBranch_yClass, map_zero] at hpol
  have hzero : rightBranch K a = 0 := (mul_eq_zero.mp hpol).resolve_right X_ne_zero
  apply a.property
  change nodeResidue K a = 0
  rw [nodeResidue_eq_right, hzero, map_zero]

/-- The actual ordinary split node is singular at its original origin. -/
theorem actualSplitNodeOrigin_not_smoothAt (K : Type) [Field K] :
    ¬ SmoothAt (nodeGround K) (nodeOrigin K) := by
  intro h
  let _ := actualSmoothAt_stalk_isDomain (nodeGround K) (nodeOrigin K) h
  let S := Localization.AtPrime (nodeOrigin K).asIdeal
  let e := (Spec.stalkIso (CommRingCat.of (CoordinateRing K))
    (nodeOrigin K)).commRingCatIsoToRingEquiv
  let _ : IsDomain S := e.symm.injective.isDomain _
  have hxy : algebraMap (CoordinateRing K) S (xClass K) *
      algebraMap (CoordinateRing K) S (yClass K) = 0 := by
    rw [← map_mul, xClass_mul_yClass, map_zero]
  exact (mul_eq_zero.mp hxy).elim (nodeOriginStalkX_ne_zero K) (nodeOriginStalkY_ne_zero K)

set_option maxHeartbeats 1000000 in
-- The smooth neighbourhood is pulled back along the actual étale chart.
/-- Smoothness of relative dimension one pulls back along an étale
chart over the genuine original field. -/
theorem actualSmoothAt_etaleLift {K : Type} [Field K] {X U : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) (i : U ⟶ X) [Etale i]
    {x : U} (hx : SmoothAt q (i x)) : SmoothAt (i ≫ q) x := by
  obtain ⟨V, j, hj, y, hy, hs⟩ := hx
  let _ : IsOpenImmersion j := hj
  let _ : SmoothOfRelativeDimension 1 (j ≫ q) := hs
  obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := j) (g := i) y x hy
  let p := pullback.fst j i
  let t := pullback.snd j i
  let _ : Etale p := inferInstanceAs (Etale (pullback.fst j i))
  let _ : SmoothOfRelativeDimension 0 p :=
    (Etale.iff_smoothOfRelativeDimension_zero _).mp inferInstance
  refine ⟨pullback j i, t, inferInstance, z, hz, ?_⟩
  have hti : t ≫ i = p ≫ j := pullback.condition.symm
  rw [← Category.assoc, hti, Category.assoc]
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (p ≫ (j ≫ q)))

/-- The actual nonsmooth subset on an étale split node chart is exactly
its original node origin preimage. -/
theorem actualEtaleSplitNodeChart_not_smoothAt_iff {K : Type} [Field K] {X U : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (i : U ⟶ X) [Etale i] (j : U ⟶ NodeModel K) [Etale j]
    (h : i ≫ q = j ≫ nodeGround K) (x : U) :
    ¬ SmoothAt q (i x) ↔ j x = nodeOrigin K := by
  constructor
  · intro hns
    by_contra hne
    have hs := actualSmoothAt_etaleLift (nodeGround K) j (node_smooth_away_origin K _ hne)
    exact hns (actualSmoothAt_of_etaleLift q i x (h.symm ▸ hs))
  · intro hx hs
    let _ : LocallyOfFiniteType (nodeGround K) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
        (RingHom.finiteType_algebraMap.mpr inferInstance)
    have hs' := actualSmoothAt_etaleLift q i hs
    exact actualSplitNodeOrigin_not_smoothAt K
      (hx ▸ actualSmoothAt_of_etaleLift (nodeGround K) j x (h ▸ hs'))

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))

private theorem smoothAt_isOpen : IsOpen {x : X | SmoothAt q x} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨U, j, hj, y, hy, h⟩
  let _ : IsOpenImmersion j := hj
  exact ⟨Set.range j, fun _ ⟨z, hz⟩ ↦ ⟨U, j, hj, z, hz, h⟩,
    j.isOpenEmbedding.isOpen_range, ⟨y, hy⟩⟩

/-- The exact closed subset of nonsmooth points of the original curve. -/
def actualNodalSingularClosed : Closeds X :=
  ⟨{x : X | ¬ SmoothAt q x}, (smoothAt_isOpen q).isClosed_compl⟩

/-- The original reduced closed singular scheme. -/
abbrev actualNodalSingularScheme := (vanishingIdeal (actualNodalSingularClosed q)).subscheme

/-- The literal original singular closed immersion. -/
abbrev actualNodalSingularι : actualNodalSingularScheme q ⟶ X :=
  (vanishingIdeal (actualNodalSingularClosed q)).subschemeι

/-- The literal original closed singular immersion has exactly the
original nonsmooth points as image. -/
theorem actualNodalSingularι_range : Set.range (actualNodalSingularι q) = {x | ¬ SmoothAt q x} := by
  rw [actualNodalSingularι, range_subschemeι]
  rfl

instance : IsReduced (actualNodalSingularScheme q) := vanishingIdeal_subscheme_isReduced _

private theorem enat_eq_one_of_pos_of_le (d : ℕ∞) (hp : 0 < d) (hl : d ≤ 1) : d = 1 :=
  le_antisymm hl (Order.one_le_iff_pos.mpr hp)

attribute [local instance] specializationOrder

private theorem coheight_le_one_of_curve (hDim : topologicalKrullDim X ≤ 1) (x : X) :
    coheight x ≤ 1 := by
  have h := coheight_le_krullDim x
  rw [← krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := ↥X))] at h
  exact WithBot.coe_le_coe.mp (h.trans hDim)

/-- All singular points of the actual nodal curve are closed when its
actual underlying scheme has dimension at most one. -/
theorem actualNodalSingularPoint_isClosed (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1)
    (x : actualNodalSingularClosed q) : IsClosed ({x.val} : Set X) := by
  let Z := irreducibleComponent x.val
  have hZ : Z ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents _
  have hxZ : x.val ∈ Z := mem_irreducibleComponent
  let y := hZ.1.genericPoint
  have hy := hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
  have hxy : x.val < y := by
    have hle : x.val ≤ y := by
      change y ⤳ x.val
      exact specializes_iff_mem_closure.mpr (hy.symm ▸ hxZ)
    refine lt_of_le_of_ne hle ?_
    intro he
    exact x.property (he ▸ actualNodal_componentGenericPoint_smoothAt q hNodal hZ hy)
  have hco : coheight x.val = 1 := by
    have h := coheight_strictAnti hxy
      ((coheight_le_one_of_curve hDim y).trans_lt (by norm_num : (1 : ℕ∞) < ⊤))
    exact enat_eq_one_of_pos_of_le _ (zero_le.trans_lt h) (coheight_le_one_of_curve hDim _)
  apply closure_eq_iff_isClosed.mp
  apply Set.Subset.antisymm _ subset_closure
  intro z hz
  have hle : z ≤ x.val := specializes_iff_mem_closure.mpr hz
  by_contra hne
  have h := coheight_strictAnti (lt_of_le_of_ne hle hne)
    ((coheight_le_one_of_curve hDim x.val).trans_lt (by norm_num : (1 : ℕ∞) < ⊤))
  exact not_lt_of_ge (coheight_le_one_of_curve hDim z) (hco ▸ h)

/-- The reduced closed original singular locus is a finite scheme over
an actual nodal curve of dimension at most one. -/
theorem actualNodalSingularScheme_finite [IsNoetherian X]
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    Finite ↥(actualNodalSingularScheme q) := by
  let S := actualNodalSingularClosed q
  let _ : QuasiSober ↥S := (IsClosedEmbedding.subtypeVal S.isClosed).quasiSober
  let _ : NoetherianSpace ↥S := IsInducing.subtypeVal.noetherianSpace
  have hClosed (x : ↥S) : IsClosed ({x} : Set ↥S) := by
    have hEq : (Subtype.val : ↥S → X) ⁻¹' {x.val} = {x} := by
      ext y
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    rw [← hEq]
    exact (actualNodalSingularPoint_isClosed q hNodal hDim x).preimage continuous_subtype_val
  have hIrr (x : ↥S) : ({x} : Set ↥S) ∈ irreducibleComponents ↥S := by
    refine ⟨isIrreducible_singleton, ?_⟩
    intro W hW hxW
    let y := hW.closure.genericPoint
    have hy : closure {y} = closure W :=
      hW.closure.isGenericPoint_genericPoint (isClosed_closure (s := W))
    rw [(hClosed y).closure_eq] at hy
    have hWy : W ⊆ {y} := hy ▸ subset_closure
    have hxy : x = y := hWy (hxW (Set.mem_singleton x))
    exact hxy.symm ▸ hWy
  let g (x : ↥S) : irreducibleComponents ↥S := ⟨{x}, hIrr x⟩
  let _ : Finite (irreducibleComponents ↥S) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let _ : Finite ↥S := Finite.of_injective g
    (fun _ _ h ↦ Set.singleton_injective (congrArg Subtype.val h))
  let i := actualNodalSingularι q
  let F (x : actualNodalSingularScheme q) : ↥S :=
    ⟨i x, by
      change i x ∈ {x | ¬ SmoothAt q x}
      rw [← actualNodalSingularι_range q]
      exact Set.mem_range_self x⟩
  exact Finite.of_injective F
    (fun _ _ h ↦ i.isClosedEmbedding.injective (congrArg Subtype.val h))

end WP.AlgebraicGeometry.MarkedCurves
