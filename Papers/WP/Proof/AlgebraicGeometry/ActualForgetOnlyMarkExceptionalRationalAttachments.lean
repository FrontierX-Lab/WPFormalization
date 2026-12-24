import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkExceptionalConductorPointCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalOpenSectionPointSpec
import Papers.WP.Proof.AlgebraicGeometry.ActualRetainedClopenAffine

/-! The four original conductor points lift to the genuine exceptional and retained
opens in the normalized exceptional chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev J := cartesianStableFamily F y
private abbrev X := (J F y).prestable.curve
private abbrev q := (J F y).prestable.projection
private abbrev t := pullback.fst F.prestable.projection y

variable [IsReduced (X F y)] [IsNoetherian (X F y)] [IsProper (q F y)]
    {m n : ℕ} (O : Fin m → F.prestable.curve.Opens)
    (A : ∀ i, (actualStableCanonicalModuleLine_arbitraryBase F).over (O i) ≅
      SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over (O i)))
    (e : Fin (n + 1) ≃ IrreducibleComponent (X F y)) (j : Fin (n + 1))
    (D : ActualForgetOnlyMarkExceptionalChartData F y O A e j)

private abbrev N := (actualGenericStalkCoproductMap (X F y)).normalization
private abbrev ν := (actualGenericStalkCoproductMap (X F y)).fromNormalization
private abbrev s := actualNodalSingularι (q F y)
private abbrev a := pullback.fst (ν F y) (s F y)
private abbrev π := actualNormalizationComponentι (q F y) e j
private abbrev hc := actualNormalizationComponentι_isClosed_range (q F y) e j
private abbrev W (i : Fin m) := t F y ⁻¹ᵁ O i
private abbrev u := actualZariskiGluedLine_restrictTransition O
  (fun i j => (actualOpenFrameTransition O A i j).val) (t F y)
private abbrev U := actualZariskiLinePowerSections_nonvanishing (W F y O) (u F y O A) D.sectionPower
private abbrev Uₙ := (ν F y) ⁻¹ᵁ U F y O A e j D
private abbrev V := (a F y ≫ ν F y) ⁻¹ᵁ U F y O A e j D
private abbrev U₀ := (π F y e j) ⁻¹ᵁ Uₙ F y O A e j D
private abbrev r := ν F y ≫ q F y

/-- The affine retained normalization over the actual exceptional canonical chart. -/
abbrev actualForgetOnlyMarkExceptionalChartRetainedOpen : (N F y).Opens :=
  actualClopenComplement (π F y e j) (hc F y e j) ⊓ Uₙ F y O A e j D

private abbrev C := actualForgetOnlyMarkExceptionalChartRetainedOpen F y O A e j D
private abbrev a₀ := (a F y).resLE (Uₙ F y O A e j D) (V F y O A e j D) le_rfl
private abbrev π₀ := (π F y e j).resLE (Uₙ F y O A e j D) (U₀ F y O A e j D) le_rfl
private abbrev π₁ := (N F y).homOfLE (inf_le_right : C F y O A e j D ≤ Uₙ F y O A e j D)
private abbrev eB := actualForgetOnlyMarkExceptionalBranchCoordinates F y O A e j D

set_option maxHeartbeats 2900000 in
-- Partition the genuine normalized open into the exceptional component and its retained components.
omit [IsAlgClosed K] in
/-- Each of the retained normalized pieces is affine, hence so is their disjoint union. -/
theorem actualForgetOnlyMarkExceptionalChartRetainedOpen_isAffine :
    IsAffineOpen (C F y O A e j D) := by
  let _ : ∀ k, IsOpenImmersion (actualNormalizationComponentι (q F y) e k) := fun k => inferInstance
  exact actualClopenRetained_isAffine (actualNormalizationComponentι (q F y) e)
    (actualNormalizationComponentι_iSup_opensRange (q F y) e)
    (actualNormalizationComponentι_pairwise_disjoint (q F y) e) j (hc F y e j)
    (Uₙ F y O A e j D) D.retained_affine

section RationalPoints

variable [Finite ↥(actualNodalNormalizedConductor (q F y))]
    [LocallyOfFiniteType ((a F y ≫ ν F y) ≫ q F y)]

private instance : Finite ↥(V F y O A e j D).toScheme :=
  Finite.of_injective Subtype.val Subtype.val_injective

/-- The original conductor point as a rational point on the normalized open. -/
abbrev actualForgetOnlyMarkExceptionalRationalBranch (i k : Fin 2) :=
  finiteReducedScheme_rationalPoint ((V F y O A e j D).ι ≫ ((a F y ≫ ν F y) ≫ q F y))
    (eB F y O A e j D (i, k)) ≫ a₀ F y O A e j D

private abbrev branch := actualForgetOnlyMarkExceptionalRationalBranch F y O A e j D

/-- The rational branch lies over the original ground point. -/
theorem actualForgetOnlyMarkExceptionalRationalBranch_ground (i k : Fin 2) :
    branch F y O A e j D i k ≫ (Uₙ F y O A e j D).ι ≫ r F y = 𝟙 _ := by
  simp only [branch, actualForgetOnlyMarkExceptionalRationalBranch, Category.assoc,
    Scheme.Hom.resLE_comp_ι_assoc, r]
  simpa only [Category.assoc] using finiteReducedScheme_rationalPoint_ground
    ((V F y O A e j D).ι ≫ ((a F y ≫ ν F y) ≫ q F y)) (eB F y O A e j D (i, k))

/-- The rational branch lifts the actual point of the original normalized conductor. -/
theorem actualForgetOnlyMarkExceptionalRationalBranch_closedPoint (i k : Fin 2) :
    (branch F y O A e j D i k (IsLocalRing.closedPoint K)).val =
      a F y (eB F y O A e j D (i, k)).val := by
  rw [branch, actualForgetOnlyMarkExceptionalRationalBranch, Scheme.Hom.comp_apply,
    finiteReducedScheme_rationalPoint_apply, Scheme.Hom.coe_resLE_apply]

omit [IsAlgClosed K] [CharZero K] in
private theorem liftRationalPoint {V Y : Scheme.{0}} (a : V ⟶ Y) [IsOpenImmersion a]
    (p : Spec (CommRingCat.of K) ⟶ Y) (hx : p (IsLocalRing.closedPoint K) ∈ Set.range a) :
    ∃ z : Spec (CommRingCat.of K) ⟶ V, z ≫ a = p := by
  let : Subsingleton ↥(Spec (CommRingCat.of K)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
  have hp : Set.range p ⊆ Set.range a := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint K)]
    exact hx
  exact ⟨IsOpenImmersion.lift a p hp, IsOpenImmersion.lift_fac a p hp⟩

set_option maxHeartbeats 2800000 in
-- Use the genuine branch point and the inverse image defining the original open.
/-- The first branch lifts to the actual exceptional component open. -/
theorem actualForgetOnlyMarkExceptionalRationalBranch_liftExceptional (i : Fin 2) :
    ∃ p : Spec (CommRingCat.of K) ⟶ (U₀ F y O A e j D).toScheme,
      p ≫ π₀ F y O A e j D = branch F y O A e j D i 0 := by
  let _ : IsOpenImmersion (π₀ F y O A e j D) := by
    dsimp only [π₀]
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    infer_instance
  apply liftRationalPoint
  obtain ⟨z, hz⟩ := actualForgetOnlyMarkExceptionalBranchCoordinates_exceptional F y O A e j D i
  let x := branch F y O A e j D i 0 (IsLocalRing.closedPoint K)
  have hPoint := actualForgetOnlyMarkExceptionalRationalBranch_closedPoint F y O A e j D i 0
  have hzx : π F y e j z = x.val := hz.trans hPoint.symm
  refine ⟨⟨z, ?_⟩, Subtype.ext ?_⟩
  · change π F y e j z ∈ Uₙ F y O A e j D
    rw [hzx]
    exact x.property
  · rw [Scheme.Hom.coe_resLE_apply]
    exact hzx

set_option maxHeartbeats 2800000 in
-- The actual second branch belongs to the clopen complement within the original open.
/-- The second branch lifts to the actual retained normalization open. -/
theorem actualForgetOnlyMarkExceptionalRationalBranch_liftRetained (i : Fin 2) :
    ∃ p : Spec (CommRingCat.of K) ⟶ (C F y O A e j D).toScheme,
      p ≫ π₁ F y O A e j D = branch F y O A e j D i 1 := by
  apply liftRationalPoint
  let x := branch F y O A e j D i 1 (IsLocalRing.closedPoint K)
  have hx : x.val ∈ C F y O A e j D := by
    refine ⟨?_, x.property⟩
    change x.val ∉ Set.range (π F y e j)
    have hPoint : x.val = a F y (eB F y O A e j D (i, 1)).val :=
      actualForgetOnlyMarkExceptionalRationalBranch_closedPoint F y O A e j D i 1
    rw [hPoint]
    exact actualForgetOnlyMarkExceptionalBranchCoordinates_retained F y O A e j D i
  refine ⟨⟨x.val, hx⟩, Subtype.ext ?_⟩
  exact (N F y).homOfLE_apply (inf_le_right : C F y O A e j D ≤ Uₙ F y O A e j D)
    ⟨x.val, hx⟩

end RationalPoints

end WP.AlgebraicGeometry.MarkedCurves
