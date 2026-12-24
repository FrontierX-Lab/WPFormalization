import Papers.WP.Proof.AlgebraicGeometry.ActualCochainClassAugmentationScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalOrderedCechPositiveExactFromH1
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechLastVertex
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualPolarAffineRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualRefinedTwoOpenOrderedCocycleCartesian
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointGeometricMarkedPoleClass

/-! The exact augmented Čech complex on each original stable geometric fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TensorProduct
open WP.Geometry.Prestable WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R]
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev σ := F.prestable.marks (0 : Fin 1)

variable {U V : (X F).Opens} (A : ActualPolarAffineRefinement U V)

/-- The true ordered cocycle of an original overlap function, inside the augmented complex. -/
abbrev actualPoleOrderedCycle (w : Γ(X F, U ⊓ V)) :=
  actualRefinedTwoOpenOrderedCocycle
    ((affineGroundModuleSheafFunctor (q F)).obj (SheafOfModules.unit (X F).ringCatSheaf))
    (actualPolarOpenPair U V) A.opens A.label A.refines w

/-- The original augmentation, with the actual overlap function as one additional one-cocycle. -/
abbrev actualPoleAugmentedCech (w : Γ(X F, U ⊓ V)) :=
  actualCochainClassAugmentation (actualStructureAugmentedOrderedCech (q F) A.opens)
    (actualPoleOrderedCycle F A w).val
    (show ((actualStructureAugmentedOrderedCech (q F) A.opens).d 2 3).hom
      (actualPoleOrderedCycle F A w).val = 0 from by
        rw [actualStructureAugmentedOrderedCech_d_succ]
        exact (actualPoleOrderedCycle F A w).property)

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra R K]

private abbrev u := Spec.map (CommRingCat.ofHom (algebraMap R K))
private abbrev Y := pullback (q F) (u (R := R) (K := K))
private abbrev g := pullback.fst (q F) (u (R := R) (K := K))
private abbrev p := pullback.snd (q F) (u (R := R) (K := K))

private theorem nonemptyComponentList (Z : Scheme.{0}) [IsNoetherian Z] [Nonempty Z] :
    ∃ n : ℕ, Nonempty (Fin (n + 1) ≃ IrreducibleComponent Z) := by
  let C := IrreducibleComponent Z
  let x := Classical.choice (inferInstance : Nonempty Z)
  let : Nonempty C := ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩⟩
  let : Finite C := (NoetherianSpace.finite_irreducibleComponents (α := ↥Z)).to_subtype
  let : Fintype C := Fintype.ofFinite C
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Fintype.card_pos : 0 < Fintype.card C))
  exact ⟨n, ⟨(finCongr hn.symm).trans (Fintype.equivFin C).symm⟩⟩

set_option maxHeartbeats 3300000 in
-- The actual degree-one correction is the same original inverse parameter on every fibre.
/-- Over any algebraically closed characteristic-zero geometric fibre, the
tensored augmented complex is exact from the constants through every higher degree. -/
theorem actualStableOnePoint_geometricPoleAugmentedCech_scalarExact
    (hU : IsAffineOpen U) (hCover : U ⊔ V = ⊤)
    (hV : (V : Set (X F)) = (Set.range (σ F))ᶜ)
    (hs : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ σ F ⁻¹ᵁ U)
    (t : Γ(X F, U))
    (hKer : RingHom.ker (actualMarkedOpenEvaluation (σ F) U hs) = Ideal.span {t})
    (w : Γ(X F, U ⊓ V)) (hInv : actualPoleRestrict inf_le_left t * w = 1) :
    actualCochainScalarExact (actualPoleAugmentedCech F A w) K := by
  let H := IsPullback.of_hasPullback (q F) (u (R := R) (K := K))
  let P := F.prestable.geometricFibres K (u (R := R) (K := K))
  let : IsProper (q F) := F.prestable.proper
  let : (X F).IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  let : IsProper (p (K := K) F) := P.proper
  let : (Y (K := K) F).IsSeparated := ⟨by rw [← terminal.comp_from (p (K := K) F)]; infer_instance⟩
  let : IsIntegral (Y (K := K) F) :=
    actualStableOnePointField_isIntegral (cartesianStableFamily F (u (R := R) (K := K)))
  let : IsLocallyNoetherian (Y (K := K) F) := LocallyOfFiniteType.isLocallyNoetherian (p (K := K) F)
  let : CompactSpace ↥(Y (K := K) F) := QuasiCompact.compactSpace_of_compactSpace (p (K := K) F)
  let : IsNoetherian (Y (K := K) F) := ⟨⟩
  let : IsAffineHom (g (K := K) F) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip inferInstance
  let Q := (affineGroundModuleSheafFunctor (p (K := K) F)).obj
    (SheafOfModules.unit (Y (K := K) F).ringCatSheaf)
  let A' := A.pullback (g (K := K) F)
  let O (b : Bool) := (g (K := K) F) ⁻¹ᵁ actualPolarOpenPair U V b
  let hRefines (i : Fin A'.count) : A'.opens i ≤ O (A'.label i) :=
    (g (K := K) F).preimage_mono (A.refines i)
  have hCovers (b : Bool) :
      (⨆ i : {i // A'.label i = b}, A'.opens i.val) = O b := by
    cases b <;> exact A'.covers _
  let w' : Γ(Y (K := K) F, O false ⊓ O true) := (g (K := K) F).app (U ⊓ V) w
  let B := actualTwoOpenObstructionOnRefinement Q O A'.opens A'.label hRefines
  have hb : B w' ≠ 0 := by
    intro h
    obtain ⟨a, b, hab⟩ := actualTwoOpenObstructionOnRefinement_zero_lifts
      Q O A'.opens A'.label hRefines hCovers w' h
    have hn := actualStableOnePoint_inverseParameter_geometric_not_mem_difference
      (K := K) F U V hU hCover hV hs t hKer w hInv
    exact hn ⟨(a, b), hab⟩
  let C := actualStructureAugmentedOrderedCech (q F) A.opens
  let E := actualStructureAugmentedOrderedCech (p (K := K) F) A'.opens
  let c := actualPoleOrderedCycle F A w
  let z := actualRefinedTwoOpenOrderedCocycle Q O A'.opens A'.label hRefines w'
  let zE : E.X 2 := z.val
  have hc : (C.d 2 3).hom c.val = 0 := by
    rw [actualStructureAugmentedOrderedCech_d_succ]
    exact c.property
  have hz : (E.d 2 3).hom zE = 0 := by
    rw [actualStructureAugmentedOrderedCech_d_succ]
    exact z.property
  have hCover' : iSup A'.opens = ⊤ := (g (K := K) F).iSup_preimage_eq_top (A.iSup_eq_top hCover)
  let d := actualFiniteOrderedCechHomologyOneEquivOpenCover Q A'.opens
  let n := actualFiniteOrderedCechHomologyOneEquivNativeStructure (p (K := K) F)
    A'.opens hCover' A'.affine
  have hRank : Module.finrank K (OpenCoverLinearCechH1 Q A'.opens) = 1 :=
    (d.symm.trans n).finrank_eq.trans P.genus
  have hi : Function.Injective (E.d 0 1).hom := by
    rw [actualStructureAugmentedOrderedCech_d_zero]
    intro a b hab
    apply P.constants.injective
    exact (actualFiniteOrderedCech_topCochain_injective Q A'.opens hCover') hab
  have hZero : Function.Exact (E.d 0 1).hom (E.d 1 2).hom := by
    rw [actualStructureAugmentedOrderedCech_d_zero, actualStructureAugmentedOrderedCech_d_succ]
    intro a
    constructor
    · intro ha
      obtain ⟨b, hb⟩ := exists_topSection_of_actualOrderedCechCycle Q A'.opens hCover' a ha
      obtain ⟨r, hr⟩ := P.constants.surjective b
      refine ⟨r, ?_⟩
      exact (congrArg (actualFiniteOrderedCech_topCochain Q A'.opens) hr).trans (funext hb)
    · rintro ⟨r, rfl⟩
      exact actualStructureOrderedCechAugmentation_cycle (p (K := K) F) A'.opens r
  have hNot : zE ∉ LinearMap.range (E.d 1 2).hom := by
    rw [actualStructureAugmentedOrderedCech_d_succ]
    exact hb ∘ (actualRefinedTwoOpenOrderedCocycle_mem_boundary_iff Q O
      A'.opens A'.label hRefines w').mp
  have hGen (b : E.X 2) (h : (E.d 2 3).hom b = 0) :
      ∃ a : E.X 1, ∃ r : K, (E.d 1 2).hom a + r • zE = b := by
    rw [actualStructureAugmentedOrderedCech_d_succ] at h ⊢
    exact actualRefinedTwoOpenOrderedCocycle_span_cycles_of_finrankOne O
      A'.opens A'.label hRefines Q hRank w' hb ⟨b, h⟩
  have hAbove (j : ℕ) : Function.Exact (E.d (j + 2) (j + 3)).hom (E.d (j + 3) (j + 4)).hom := by
    rw [actualStructureAugmentedOrderedCech_d_succ, actualStructureAugmentedOrderedCech_d_succ]
    obtain ⟨_, ⟨s⟩⟩ := nonemptyComponentList (Y (K := K) F)
    let L := SheafOfModules.unit (Y (K := K) F).ringCatSheaf
    let e := coproductUniqueIso (fun _ : PUnit => L)
    let : L.IsQuasicoherent := (SheafOfModules.isQuasicoherent _).prop_of_iso e
      (inferInstance : (SheafOfModules.free (R := (Y (K := K) F).ringCatSheaf)
        PUnit).IsQuasicoherent)
    apply actualFiniteOrderedCechComplex_exact_above_one_of_local_exactOne Q IsAffineOpen _ A.count
      A'.opens A'.affine j
    intro W hW r V' hV'
    apply actualFiniteOrderedCech_exact_one_of_affine_union (p (K := K) F) L V'
    exact actualNodal_subopen_of_affine_isAffine (p (K := K) F) P.nodal
      P.dimension.le s hW (iSup_le hV')
  obtain ⟨hInj, hExact⟩ := actualCochainClassAugmentation_exact_of_generated E zE hz
    hi hZero hNot hGen hAbove
  let e := actualStructureAugmentedCechCartesianEquiv (q F) A.opens A.affine H
  have he (j : ℕ) (x : K ⊗[R] C.X j) :
      e (j + 1) ((C.d j (j + 1)).hom.lTensor K x) = (E.d j (j + 1)).hom (e j x) := by
    have hx : (C.d j (j + 1)).hom.lTensor K x =
        AlgebraTensorModule.lTensor K K (C.d j (j + 1)).hom x := by
      induction x using TensorProduct.inductionOn with
      | tmul => rfl
      | add a b ha hb => simp only [map_add, ha, hb]
    rw [hx]
    exact actualStructureAugmentedCechCartesianEquiv_d (q F) A.opens A.affine H j x
  have hcZ : e 2 ((1 : K) ⊗ₜ[R] c.val) = zE := by
    exact actualStructureAugmentedCechCartesianEquiv_refinedTwoOpenCocycle (q F) (p (K := K) F)
      (g (K := K) F) H A.opens A.affine (actualPolarOpenPair U V) A.label A.refines w
  exact actualCochainClassAugmentation_scalarExact_of_equivs C E c.val hc zE hz
    e he hcZ hInj hExact

end WP.AlgebraicGeometry.MarkedCurves
