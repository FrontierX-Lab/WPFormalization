import Papers.WP.Proof.AlgebraicGeometry.ActualNodalClosedIntersection
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedUnionNativeCohomology
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedUnionPushout

/-! The native H¹ of the actual nodal curve surjects onto each original
reduced component in every genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsReduced X] {g : ℕ}
  (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q g)

include F

set_option maxHeartbeats 2200000 in
-- Both the finite rational intersection and the H¹ sequence use the same original subschemes.
/-- The actual closed-union map followed by component projection
surjects from the original native H¹ to that of the old reduced component. -/
theorem exists_actualNodal_closedComponent_nativeH1_surjection
    (I : X.IdealSheafData) [IsReduced I.subscheme]
    (hI : Set.range I.subschemeι ∈ irreducibleComponents X) :
    ∃ a : nativeStructureCohomology q 1 →ₗ[K] nativeStructureCohomology (I.subschemeι ≫ q) 1,
      Function.Surjective a := by
  let : IsProper q := F.proper
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
  let : X.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : IsNoetherian X := ⟨⟩
  let A := X.affineCover.finiteSubcover
  let j := (Fintype.equivFin A.I₀).symm
  let U (i : Fin (Fintype.card A.I₀)) := (A.f (j i)).opensRange
  have hAff (i : Fin (Fintype.card A.I₀)) : IsAffineOpen (U i) := by
    let : IsAffine (A.X (j i)) := by dsimp [A]; infer_instance
    exact isAffineOpen_opensRange (A.f (j i))
  have hCov : iSup U = ⊤ :=
    (j.surjective.iSup_comp (fun i => (A.f i).opensRange)).trans A.iSup_opensRange
  let Z := Set.range I.subschemeι
  let J := vanishingIdeal (otherComponentsClosed Z)
  have hUnion : Set.range I.subschemeι ∪ Set.range J.subschemeι = Set.univ := by
    change Z ∪ Set.range (otherComponentsι Z) = Set.univ
    rw [range_otherComponentsι, Set.eq_univ_iff_forall]
    intro x
    have hx : x ∈ ⋃₀ irreducibleComponents X := by
      rw [sUnion_irreducibleComponents]
      trivial
    obtain ⟨W, hW, hxW⟩ := hx
    by_cases h : W = Z
    · exact Or.inl (h ▸ hxW)
    · exact Or.inr ⟨W, hW, h, hxW⟩
  have hInf : I ⊓ J = ⊥ := by
    have h := closedUnion_ker_inf_eq_bot I.subschemeι J.subschemeι hUnion
    rw [ker_subschemeι, ker_subschemeι] at h
    exact h
  let V := pullback I.subschemeι J.subschemeι
  let Points (_ : ↥V) := Spec (CommRingCat.of K)
  let : Finite ↥V := finite_closedComponent_intersection q F Z hI I.subschemeι rfl
  obtain ⟨a, -, ⟨hPts⟩⟩ :=
    actualNodal_closedComponentIntersection_rationalPoints_isColimit q F Z hI I.subschemeι rfl
  let e : (∐ Points) ≅ V :=
    (colimit.isColimit (Discrete.functor Points)).coconePointUniqueUpToIso hPts
  let : IsAffine (I ⊔ J).subscheme :=
    IsAffine.of_isIso ((closedUnion_subschemeIntersection_isPullback I J).isoPullback.hom ≫ e.inv)
  let S := actualClosedUnionOrderedCechShortComplex U q I J
  let hS := actualClosedUnionOrderedCech_shortExact U q I J hInf hAff
  let eX : S.X₁.homology 1 ≃ₗ[K] nativeStructureCohomology q 1 :=
    actualFiniteOrderedCechHomologyOneEquivNativeStructure q U hCov hAff
  let eMid := actualClosedUnion_middleHomologyOneEquiv U q I J hCov hAff
  have hC₃ : Subsingleton (S.X₃.homology 1) :=
    actualClosedUnionOrderedCech_intersectionH1_zero U q I J hCov
  let f := (HomologicalComplex.homologyMap S.f 1).hom
  let c := (HomologicalComplex.homologyMap S.g 1).hom
  have hExact : Function.Exact f c :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hS.homology_exact₂ 1)
  have hf : Function.Surjective f := fun x => (hExact x).mp (hC₃.elim _ _)
  let pr := LinearMap.fst K (nativeStructureCohomology (I.subschemeι ≫ q) 1)
    (nativeStructureCohomology (J.subschemeι ≫ q) 1)
  have hPr : Function.Surjective pr := fun y => ⟨(y, 0), rfl⟩
  exact ⟨pr.comp (eMid.toLinearMap.comp (f.comp eX.symm.toLinearMap)),
    hPr.comp (eMid.surjective.comp (hf.comp eX.symm.surjective))⟩

/-- Each original reduced closed component of an arbitrary-genus nodal
field curve has finite-dimensional native first structure cohomology. -/
theorem actualNodal_closedComponent_nativeH1_finite
    (I : X.IdealSheafData) [IsReduced I.subscheme]
    (hI : Set.range I.subschemeι ∈ irreducibleComponents X) :
    Module.Finite K (nativeStructureCohomology (I.subschemeι ≫ q) 1) := by
  let := F.finiteH1
  obtain ⟨a,ha⟩ := exists_actualNodal_closedComponent_nativeH1_surjection q F I hI
  exact Module.Finite.of_surjective a ha

end WP.AlgebraicGeometry.MarkedCurves
