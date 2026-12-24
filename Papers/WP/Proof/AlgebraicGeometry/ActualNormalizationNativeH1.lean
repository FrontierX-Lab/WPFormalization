import Papers.WP.Proof.AlgebraicGeometry.ActualCoproductOrderedCechHomology
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteCurveNormalizationDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualGenericStalkNormalizationComponents
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualProperIntegralCurveNativeH1Graph
import Papers.WP.Proof.AlgebraicGeometry.NativeStructureCohomologyIso

/-! Native first cohomology of the actual original normalization and its components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] {n : ℕ}
  (e : Fin (n + 1) ≃ IrreducibleComponent X)

/-- The structure map of an original normalized irreducible component. -/
abbrev actualNormalizedComponentGround (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j) ≫ q

set_option maxHeartbeats 2500000 in
-- The normalization isomorphism identifies the native cohomology with that of the same cover.
/-- Native first structure cohomology of the original normalization is the
product of the first cohomologies of its actual normalized components. -/
def actualNormalizationNativeH1Equiv :
    nativeStructureCohomology ((actualGenericStalkCoproductMap X).fromNormalization ≫ q) 1 ≃ₗ[K]
      (∀ j, nativeStructureCohomology (actualNormalizedComponentGround q e j) 1) := by
  let N := fun j => actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
  let v := actualReducedCurveComponentNormalizationMap e
  let p := v ≫ q
  let : IsFinite v := actualReducedCurveComponentNormalizationMap_finite e q
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
  let A := X.affineCover.finiteSubcover
  let j := (Fintype.equivFin A.I₀).symm
  let U (i : Fin (Fintype.card A.I₀)) := (A.f (j i)).opensRange
  have hAff (i : Fin (Fintype.card A.I₀)) : IsAffineOpen (U i) := by
    let : IsAffine (A.X (j i)) := by dsimp [A]; infer_instance
    exact isAffineOpen_opensRange (A.f (j i))
  have hU : iSup U = ⊤ :=
    (j.surjective.iSup_comp (fun i => (A.f i).opensRange)).trans A.iSup_opensRange
  let V (i : Fin (Fintype.card A.I₀)) := v ⁻¹ᵁ U i
  have hV : iSup V = ⊤ := v.iSup_preimage_eq_top hU
  have hVA (i : Fin (Fintype.card A.I₀)) : IsAffineOpen (V i) := (hAff i).preimage v
  let comparison := actualFiniteOrderedCechHomologyOneEquivNativeStructure p V hV hVA
  let E := actualGenericStalkNormalization_componentsIso e q
  have hE : E.hom ≫ p = (actualGenericStalkCoproductMap X).fromNormalization ≫ q := by
    rw [← Category.assoc, actualGenericStalkNormalization_componentsIso_over e q]
  let whole := nativeStructureCohomologyIso
    ((actualGenericStalkCoproductMap X).fromNormalization ≫ q) p E hE 1
  let each (k : Fin (n + 1)) :
      (actualFiniteOrderedCechComplex
        (actualGroundStructurePushforward p (Sigma.ι N k)) V).homology 1 ≃ₗ[K]
        nativeStructureCohomology (actualNormalizedComponentGround q e k) 1 := by
    let u := Sigma.ι N k
    let i := actualReducedCurveComponentι (e k)
    let ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e k))
    have hu : u ≫ v = ν ≫ i := Sigma.ι_comp_desc _ _
    have hp : u ≫ p = actualNormalizedComponentGround q e k := by
      rw [← Category.assoc, hu, Category.assoc]
    let : IsFinite ν := actualIntegralSchemeNormalizationMap_finite (i ≫ q)
    let : IsFinite (u ≫ v) := hu.symm ▸ inferInstanceAs (IsFinite (ν ≫ i))
    have hW (l : Fin (Fintype.card A.I₀)) : IsAffineOpen (u ⁻¹ᵁ V l) := by
      change IsAffineOpen (u ⁻¹ᵁ v ⁻¹ᵁ U l)
      rw [← Scheme.Hom.comp_preimage]
      exact (hAff l).preimage (u ≫ v)
    let D := HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) 1
    let cmp := (D.mapIso (actualFiniteOrderedCechComplex_pushforwardIso u
      (affineGroundStructureModuleSheaf (u ≫ p)) V)).toLinearEquiv
    rw [← hp]
    exact cmp.trans (actualFiniteOrderedCechHomologyOneEquivNativeStructure (u ≫ p)
      (fun l => u ⁻¹ᵁ V l) (u.iSup_preimage_eq_top hV) hW)
  exact whole.symm.trans (comparison.symm.trans
    ((actualCoproductOrderedCechHomologyEquiv N p V 1).trans (LinearEquiv.piCongrRight each)))

/-- Each original normalized component has finite-dimensional native first cohomology. -/
theorem actualNormalizedComponent_nativeH1_finite [IsAlgClosed K] (hNodal : AtWorstNodal q)
    (j : Fin (n + 1)) :
    Module.Finite K (nativeStructureCohomology (actualNormalizedComponentGround q e j) 1) := by
  let Z := actualReducedCurveComponent (e j)
  let i := actualReducedCurveComponentι (e j)
  let ν := actualIntegralSchemeNormalizationMap Z
  have hi : Set.range i = (e j).val := by
    change Set.range (actualReducedCurveComponentι (e j)) = (e j).val
    rewrite [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    rfl
  have hZ := actualNodal_closedComponent_dimension_eq_one q hNodal i (hi.symm ▸ (e j).property)
  let : IsFinite ν := actualIntegralSchemeNormalizationMap_finite (i ≫ q)
  exact actualProperIntegralCurve_nativeH1_finite (ν ≫ i ≫ q)
    (actualIntegralCurveNormalization_dimension_eq_one (i ≫ q) hZ)

end WP.AlgebraicGeometry.MarkedCurves
