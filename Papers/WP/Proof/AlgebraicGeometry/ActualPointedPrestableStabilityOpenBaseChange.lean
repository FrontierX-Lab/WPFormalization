import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableRepresentedStabilityOpen

/-! The represented stability locus characterizes arbitrary Cartesian base changes. -/

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonObj MonoidalCategory WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T G : Scheme.{0}} {g n : ℕ} (F : PointedPrestableFamily S g n)
  (p : G ⟶ S) [LocallyOfFiniteType p] [QuasiCompact p] [GrpObj (Over.mk p)]
  (points : ∀ (L : Type) [Field L] [IsAlgClosed L] (y : Spec (CommRingCat.of L) ⟶ S),
    {v : Spec (CommRingCat.of L) ⟶ G // v ≫ p = y} ≃
      MarkedFamilyIso (pullback.snd F.projection y) (pullback.snd F.projection y)
        (fibreMarks F y) (fibreMarks F y))

include points in
private theorem actualPointedPrestable_geometricPoint_finite_iff_mem_stabilitySet
    (L : Type) [Field L] [IsAlgClosed L] (y : Spec (CommRingCat.of L) ⟶ S) :
    Finite (MarkedFamilyIso (pullback.snd F.projection y) (pullback.snd F.projection y)
        (fibreMarks F y) (fibreMarks F y)) ↔
      y (IsLocalRing.closedPoint L) ∈ actualPointedPrestableGeometricStabilitySet F := by
  let s := y (IsLocalRing.closedPoint L)
  let a : Spec (CommRingCat.of L) ⟶ Spec (S.residueField s) :=
    Spec.map (S.descResidueField (Scheme.stalkClosedPointTo y))
  have hPoint : a ≫ S.fromSpecResidueField s = y := (Scheme.SpecToEquivOfField L S).left_inv y
  have hFinite := actualPointedPrestable_representedAutomorphisms_finite_iff_identity_quasiFiniteAt
    F p s a ((actualStabilizerResiduePointsEquiv p s a).trans (points L _))
  have hProps := congrArg (fun b : Spec (CommRingCat.of L) ⟶ S ↦
    Finite (MarkedFamilyIso (pullback.snd F.projection b) (pullback.snd F.projection b)
      (fibreMarks F b) (fibreMarks F b))) hPoint
  exact (Iff.of_eq hProps.symm).trans (hFinite.trans
    (actualPointedPrestable_mem_geometricStabilitySet_iff_identity_quasiFiniteAt F p
      (fun t K _ _ b ↦ (actualStabilizerResiduePointsEquiv p t b).trans (points K _)) s).symm)

include points in
/-- A Cartesian family is geometrically stable exactly when the base map
lands in the represented geometric stability locus. -/
theorem actualPointedPrestable_cartesian_stable_iff_range_subset (b : T ⟶ S) :
    HasFiniteGeometricAutomorphisms (cartesianPrestableFamily F b) ↔
      Set.range b ⊆ actualPointedPrestableGeometricStabilitySet F := by
  refine ⟨?_, actualPointedPrestable_stableBaseChange_of_range_subset F b⟩
  rintro h _ ⟨t, rfl⟩
  let L := AlgebraicClosure (T.residueField t)
  let z := Spec.algebraMap (T.residueField t) L ≫ T.fromSpecResidueField t
  let y := z ≫ b
  have hz : z (IsLocalRing.closedPoint L) = t :=
    (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply _ _)
  have hy : y (IsLocalRing.closedPoint L) = b t :=
    (Scheme.Hom.comp_apply z b _).trans (congrArg b hz)
  let e := iteratedCartesianMarkedIso F.projection b z F.marks F.section_eq
  have hFinite : Finite (MarkedFamilyIso (pullback.snd F.projection y)
      (pullback.snd F.projection y) (fibreMarks F y) (fibreMarks F y)) :=
    @Finite.of_injective _ _ (h L z) e.automorphismEquiv.symm e.automorphismEquiv.symm.injective
  rw [← hy]
  exact (actualPointedPrestable_geometricPoint_finite_iff_mem_stabilitySet F p points L y).mp
    hFinite

include points in
/-- The geometric stability open represents the condition that the genuine
Cartesian pullback of the original marked family is stable. -/
theorem actualPointedPrestable_stabilityOpen_factorization_iff (b : T ⟶ S) :
    let U : S.Opens := ⟨actualPointedPrestableGeometricStabilitySet F,
      actualPointedPrestable_geometricStabilityLocus_isOpen_of_totalRepresentative F p points⟩
    HasFiniteGeometricAutomorphisms (cartesianPrestableFamily F b) ↔
      ∃! c : T ⟶ U, c ≫ U.ι = b := by
  intro U
  rw [actualPointedPrestable_cartesian_stable_iff_range_subset F p points b]
  constructor
  · intro h
    have hr : Set.range b ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      exact h
    refine ⟨IsOpenImmersion.lift U.ι b hr, IsOpenImmersion.lift_fac U.ι b hr, ?_⟩
    intro c hc
    rw [← cancel_mono U.ι, hc, IsOpenImmersion.lift_fac]
  · rintro ⟨c, hc, _⟩ _ ⟨t, rfl⟩
    rw [← hc, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
    exact (c t).property

end WP.AlgebraicGeometry.MarkedCurves
