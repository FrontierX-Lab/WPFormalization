import Papers.WP.Proof.AlgebraicGeometry.ActualNodalClosedIntersection
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedUnionNativeCohomology
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedUnionPushout

/-! Actual genus-zero native cohomology descends to each original closed reduced component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsReduced X]
  (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q 0)

include F

set_option maxHeartbeats 2200000 in
-- Both the finite rational intersection and the H¹ sequence use the same original subschemes.
/-- The native structure sheaf H¹ vanishes on each actual reduced
closed component of a genus-zero prestable fibre. -/
theorem actualGenusZero_closedComponent_nativeH1_zero
    (I : X.IdealSheafData) [IsReduced I.subscheme]
    (hI : Set.range I.subschemeι ∈ irreducibleComponents X) :
    Subsingleton (nativeStructureCohomology (I.subschemeι ≫ q) 1) := by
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
  let : FiniteDimensional K (nativeStructureCohomology q 1) := F.finiteH1
  have hX : Subsingleton (nativeStructureCohomology q 1) := Module.finrank_zero_iff.mp F.genus
  have hC₁ : Subsingleton (S.X₁.homology 1) := ⟨fun x y => eX.injective (hX.elim _ _)⟩
  have hC₃ : Subsingleton (S.X₃.homology 1) :=
    actualClosedUnionOrderedCech_intersectionH1_zero U q I J hCov
  let b := (HomologicalComplex.homologyMap S.f 1).hom
  let c := (HomologicalComplex.homologyMap S.g 1).hom
  have hExact : Function.Exact b c :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hS.homology_exact₂ 1)
  have hb : Function.Surjective b := fun x => (hExact x).mp (hC₃.elim _ _)
  have hC₂ : Subsingleton (S.X₂.homology 1) := ⟨fun x y => by
    obtain ⟨u, rfl⟩ := hb x
    obtain ⟨v, rfl⟩ := hb y
    exact congrArg b (hC₁.elim u v)⟩
  exact ⟨fun x y => congrArg Prod.fst (eMid.symm.injective
    (hC₂.elim (eMid.symm (x, 0)) (eMid.symm (y, 0))))⟩

/-- The original closed subscheme of any geometric irreducible component
inherits native structure cohomology vanishing in genus zero. -/
theorem actualGenusZero_irreducibleComponent_nativeH1_zero
    (Z : Set X) (hZ : Z ∈ irreducibleComponents X) :
    let I := vanishingIdeal (⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩ : Closeds X)
    Subsingleton (nativeStructureCohomology (I.subschemeι ≫ q) 1) := by
  let Z₀ : Closeds X := ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩
  let I := vanishingIdeal Z₀
  let : IsReduced I.subscheme := vanishingIdeal_subscheme_isReduced Z₀
  apply actualGenusZero_closedComponent_nativeH1_zero q F I
  rw [range_subschemeι]
  exact hZ

end WP.AlgebraicGeometry.MarkedCurves
