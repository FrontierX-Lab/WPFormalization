import Papers.WP.Proof.AlgebraicGeometry.ActualGeometricStabilizerFiniteFibres
import Papers.WP.Proof.AlgebraicGeometry.ActualGeometricStabilizerIdentityBaseChange
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.FieldTheory.AlgebraicClosure

/-! The stable locus of a pointed prestable model with a represented automorphism group. -/

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonObj MonoidalCategory CartesianMonoidalCategory WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {G : Scheme.{0}}

/-- The points with finite automorphisms on the original marked geometric fibres. -/
def actualPointedPrestableGeometricStabilitySet {S : Scheme.{0}} {g n : ℕ}
    (F : PointedPrestableFamily S g n) : Set S :=
  {s : S | ∀ (L : Type) [Field L] [IsAlgClosed L] (y : Spec (CommRingCat.of L) ⟶ S),
    y (IsLocalRing.closedPoint L) = s →
      Finite (MarkedFamilyIso (pullback.snd F.projection y) (pullback.snd F.projection y)
        (fibreMarks F y) (fibreMarks F y))}

private theorem actualGeometricGroupStabilizer_isFinite_iff_identity_isOpen
    (q : G ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] [QuasiCompact q]
    [GrpObj (Over.mk q)] :
    IsFinite q ↔ IsOpen ({η[Over.mk q].left (IsLocalRing.closedPoint K)} : Set G) := by
  apply actualGeometricStabilizer_isFinite_iff_identity_isOpen
  intro x hx
  let point := (pointEquivClosedPoint q).symm ⟨x, hx⟩
  let b : 𝟙_ _ ⟶ Over.mk q := Over.homMk point.1 point.2
  let a := GrpObj.mulRight b
  have ha : η[Over.mk q] ≫ a.hom = b := calc
    _ = lift η b ≫ μ := by simp [a, comp_lift_assoc]
    _ = b := by simpa only [Category.id_comp] using MonObj.lift_comp_one_left (𝟙 _) b
  refine ⟨(Over.forget _).mapIso a, ?_⟩
  have hx' : point.1 (IsLocalRing.closedPoint K) = x := by
    exact congrArg Subtype.val ((pointEquivClosedPoint q).apply_symm_apply ⟨x, hx⟩)
  exact (congr(($ha).left (IsLocalRing.closedPoint K))).trans hx'

private theorem actualStabilizerPullback_unit {S T : Scheme.{0}}
    (p : G ⟶ S) [GrpObj (Over.mk p)] (a : T ⟶ S) :
    letI : GrpObj (Over.mk (pullback.snd p a)) := Over.grpObjMkPullbackSnd
    η[Over.mk (pullback.snd p a)].left =
      pullback.lift (a ≫ η[Over.mk p].left) (𝟙 T) (by
        have hw : η[Over.mk p].left ≫ p = 𝟙 S := Over.w η[Over.mk p]
        rw [Category.assoc, hw, Category.comp_id, Category.id_comp]) := by
  change ((Functor.LaxMonoidal.ε (Over.pullback a)) ≫
    (Over.pullback a).map η[Over.mk p]).left = _
  rw [Over.comp_left, Over.ε_pullback_left]
  let v := ((Over.pullback a).map (η[Over.mk p] : 𝟙_ (Over S) ⟶ Over.mk p)).left
  have hv₁ : v ≫ pullback.fst p a = pullback.fst (𝟙 S) a ≫ η[Over.mk p].left :=
    pullback.lift_fst _ _ _
  have hv₂ : v ≫ pullback.snd p a = pullback.snd (𝟙 S) a := pullback.lift_snd _ _ _
  have h : pullback.fst (𝟙 S) a = pullback.snd (𝟙 S) a ≫ a := by
    simpa only [Category.comp_id] using (pullback.condition (f := 𝟙 S) (g := a))
  let k := inv (pullback.snd (𝟙 S) a)
  change k ≫ v = _
  apply pullback.hom_ext (f := p) (g := a)
  · calc
      _ = k ≫ (v ≫ pullback.fst p a) := Category.assoc _ _ _
      _ = k ≫ pullback.fst (𝟙 S) a ≫ η[Over.mk p].left := congrArg (fun t ↦ k ≫ t) hv₁
      _ = a ≫ η[Over.mk p].left := by
        simpa only [h, Category.assoc] using
          (IsIso.inv_hom_id_assoc (pullback.snd (𝟙 S) a) (a ≫ η[Over.mk p].left))
      _ = _ := (pullback.lift_fst _ _ _).symm
  · calc
      _ = k ≫ (v ≫ pullback.snd p a) := Category.assoc _ _ _
      _ = k ≫ pullback.snd (𝟙 S) a := congrArg (fun t ↦ k ≫ t) hv₂
      _ = 𝟙 T := IsIso.inv_hom_id (pullback.snd (𝟙 S) a)
      _ = _ := (pullback.lift_snd _ _ _).symm

/-- Finiteness on an actual geometric fibre is detected at the relative identity. -/
theorem actualPointedPrestable_representedAutomorphisms_finite_iff_identity_quasiFiniteAt
    {S : Scheme.{0}} {g n : ℕ} (F : PointedPrestableFamily S g n)
    (p : G ⟶ S) [LocallyOfFiniteType p] [QuasiCompact p] [GrpObj (Over.mk p)]
    (s : S) (a : Spec (CommRingCat.of K) ⟶ Spec (S.residueField s))
    (points :
      let q := p.fiberToSpecResidueField s
      let y := a ≫ S.fromSpecResidueField s
      {v : Spec (CommRingCat.of K) ⟶ pullback q a // v ≫ pullback.snd q a = 𝟙 _} ≃
        MarkedFamilyIso (pullback.snd F.projection y) (pullback.snd F.projection y)
          (fibreMarks F y) (fibreMarks F y)) :
    let y := a ≫ S.fromSpecResidueField s
    Finite (MarkedFamilyIso (pullback.snd F.projection y) (pullback.snd F.projection y)
      (fibreMarks F y) (fibreMarks F y)) ↔ p.QuasiFiniteAt (η[Over.mk p].left s) := by
  intro y
  let u := η[Over.mk p].left
  have hu : u ≫ p = 𝟙 _ := Over.w η[Over.mk p]
  let q := p.fiberToSpecResidueField s
  let r := pullback.snd q a
  have : LocallyOfFiniteType q :=
    MorphismProperty.pullback_snd p (S.fromSpecResidueField s) inferInstance
  have : QuasiCompact q :=
    MorphismProperty.pullback_snd p (S.fromSpecResidueField s) inferInstance
  have : LocallyOfFiniteType r := MorphismProperty.pullback_snd q a inferInstance
  have : QuasiCompact r := MorphismProperty.pullback_snd q a inferInstance
  let : GrpObj (Over.mk q) := Over.grpObjMkPullbackSnd
    (f := p) (g := S.fromSpecResidueField s)
  let : GrpObj (Over.mk r) := Over.grpObjMkPullbackSnd (f := q) (g := a)
  have hUnit : η[Over.mk q].left = actualStabilizerResidueIdentity p u hu s :=
    actualStabilizerPullback_unit p (S.fromSpecResidueField s)
  have hGeom : η[Over.mk r].left = pullback.lift (f := q) (g := a)
      (a ≫ actualStabilizerResidueIdentity p u hu s) (𝟙 _) (by
        rw [Category.assoc, show actualStabilizerResidueIdentity p u hu s ≫ q = 𝟙 _ from
          actualStabilizerResidueIdentity_over p u hu s, Category.comp_id, Category.id_comp]) := by
    refine (actualStabilizerPullback_unit q a).trans ?_
    apply pullback.hom_ext
    · simp only [pullback.lift_fst, hUnit]
    · simp only [pullback.lift_snd]
  calc
    _ ↔ Finite {v : Spec (CommRingCat.of K) ⟶ pullback q a // v ≫ r = 𝟙 _} :=
      ⟨fun h ↦ @Finite.of_injective _ _ h _ points.injective,
        fun h ↦ @Finite.of_injective _ _ h _ points.symm.injective⟩
    _ ↔ IsFinite r := actualGeometricPoints_finite_iff_isFinite r
    _ ↔ IsOpen ({η[Over.mk r].left (IsLocalRing.closedPoint K)} : Set ↥(pullback q a)) :=
      actualGeometricGroupStabilizer_isFinite_iff_identity_isOpen r
    _ ↔ _ := by
      rw [hGeom]
      exact (actualStabilizerIdentity_quasiFiniteAt_iff_geometricIdentity_isOpen p u hu s a).symm

/-- The quasi-finite locus of the unit detects stability for every geometric
extension of the residue field at the base point. -/
theorem actualPointedPrestable_mem_geometricStabilitySet_iff_identity_quasiFiniteAt
    {S : Scheme.{0}} {g n : ℕ} (F : PointedPrestableFamily S g n)
    (p : G ⟶ S) [LocallyOfFiniteType p] [QuasiCompact p] [GrpObj (Over.mk p)]
    (points : ∀ (s : S) (L : Type) [Field L] [IsAlgClosed L]
      (a : Spec (CommRingCat.of L) ⟶ Spec (S.residueField s)),
      let q := p.fiberToSpecResidueField s
      let y := a ≫ S.fromSpecResidueField s
      {v : Spec (CommRingCat.of L) ⟶ pullback q a // v ≫ pullback.snd q a = 𝟙 _} ≃
        MarkedFamilyIso (pullback.snd F.projection y) (pullback.snd F.projection y)
          (fibreMarks F y) (fibreMarks F y)) :
    ∀ s : S, s ∈ actualPointedPrestableGeometricStabilitySet F ↔
      p.QuasiFiniteAt (η[Over.mk p].left s) := by
  intro s
  constructor
  · intro h
    let L := AlgebraicClosure (S.residueField s)
    let a := Spec.algebraMap (S.residueField s) L
    let x : ↥(Spec (CommRingCat.of L)) := IsLocalRing.closedPoint L
    have hx : (a ≫ S.fromSpecResidueField s) x = s :=
      (Scheme.Hom.comp_apply a (S.fromSpecResidueField s) x).trans
        (Scheme.fromSpecResidueField_apply (X := S) s (a x))
    exact (actualPointedPrestable_representedAutomorphisms_finite_iff_identity_quasiFiniteAt
      F p s a (points s L a)).mp (h L (a ≫ S.fromSpecResidueField s) hx)
  · intro h L hL hAlg y hy
    subst s
    let s := y (IsLocalRing.closedPoint L)
    let a : Spec (CommRingCat.of L) ⟶ Spec (S.residueField s) :=
      Spec.map (S.descResidueField (Scheme.stalkClosedPointTo y))
    have e : a ≫ S.fromSpecResidueField s = y := (Scheme.SpecToEquivOfField L S).left_inv y
    have hf := (actualPointedPrestable_representedAutomorphisms_finite_iff_identity_quasiFiniteAt
      F p s a (points s L a)).mpr h
    exact (congrArg (fun b : Spec (CommRingCat.of L) ⟶ S ↦
      Finite (MarkedFamilyIso (pullback.snd F.projection b) (pullback.snd F.projection b)
        (fibreMarks F b) (fibreMarks F b))) e).mp hf

/-- For a represented relative marked-automorphism group, the set of points
where the original curve has finite automorphisms on all geometric fibres is open. -/
theorem actualPointedPrestable_representedFiniteGeometricAutomorphismLocus_isOpen
    {S : Scheme.{0}} {g n : ℕ} (F : PointedPrestableFamily S g n)
    (p : G ⟶ S) [LocallyOfFiniteType p] [QuasiCompact p] [GrpObj (Over.mk p)]
    (points : ∀ (s : S) (L : Type) [Field L] [IsAlgClosed L]
      (a : Spec (CommRingCat.of L) ⟶ Spec (S.residueField s)),
      let q := p.fiberToSpecResidueField s
      let y := a ≫ S.fromSpecResidueField s
      {v : Spec (CommRingCat.of L) ⟶ pullback q a // v ≫ pullback.snd q a = 𝟙 _} ≃
        MarkedFamilyIso (pullback.snd F.projection y) (pullback.snd F.projection y)
          (fibreMarks F y) (fibreMarks F y)) :
    IsOpen (actualPointedPrestableGeometricStabilitySet F) := by
  let e : S ⟶ G := η[Over.mk p].left
  have h : actualPointedPrestableGeometricStabilitySet F = e ⁻¹' {x : G | p.QuasiFiniteAt x} :=
    Set.ext fun s ↦
      actualPointedPrestable_mem_geometricStabilitySet_iff_identity_quasiFiniteAt F p points s
  rw [h]
  exact p.isOpen_quasiFiniteAt.preimage e.continuous

/-- Sections of the genuine iterated geometric fibre are the original maps to
the total representative over the same geometric point. -/
def actualStabilizerResiduePointsEquiv {S : Scheme.{0}} (p : G ⟶ S) (s : S)
    (a : Spec (CommRingCat.of K) ⟶ Spec (S.residueField s)) :
    let q := p.fiberToSpecResidueField s
    {v : Spec (CommRingCat.of K) ⟶ pullback q a // v ≫ pullback.snd q a = 𝟙 _} ≃
      {v : Spec (CommRingCat.of K) ⟶ G // v ≫ p = a ≫ S.fromSpecResidueField s} := by
  let q := p.fiberToSpecResidueField s
  let f := pullback.fst q a ≫ p.fiberι s
  let r := pullback.snd q a
  let y := a ≫ S.fromSpecResidueField s
  have hPB : IsPullback f r p y :=
    (IsPullback.of_hasPullback q a).paste_horiz
      (IsPullback.of_hasPullback p (S.fromSpecResidueField s))
  let F := fun (v : {v : Spec (CommRingCat.of K) ⟶ pullback q a // v ≫ r = 𝟙 _}) ↦
    (⟨v.1 ≫ f, by rw [Category.assoc, hPB.w, ← Category.assoc, v.2, Category.id_comp]⟩ :
      {v : Spec (CommRingCat.of K) ⟶ G // v ≫ p = y})
  let H := fun (v : {v : Spec (CommRingCat.of K) ⟶ G // v ≫ p = y}) ↦
    let h : v.1 ≫ p = (𝟙 _) ≫ y := by simpa only [Category.id_comp] using v.2
    (⟨hPB.lift v.1 (𝟙 _) h, hPB.lift_snd v.1 (𝟙 _) h⟩ :
      {v : Spec (CommRingCat.of K) ⟶ pullback q a // v ≫ r = 𝟙 _})
  refine ⟨F, H, ?_, ?_⟩
  · intro v
    apply Subtype.ext
    apply hPB.hom_ext
    · simp [F, H]
    · simpa [F, H] using v.2.symm
  · intro v
    apply Subtype.ext
    simp [F, H]

/-- The openness criterion can be applied to tests supplied by a total
representative of the original marked automorphism functor. -/
theorem actualPointedPrestable_geometricStabilityLocus_isOpen_of_totalRepresentative
    {S : Scheme.{0}} {g n : ℕ} (F : PointedPrestableFamily S g n)
    (p : G ⟶ S) [LocallyOfFiniteType p] [QuasiCompact p] [GrpObj (Over.mk p)]
    (points : ∀ (L : Type) [Field L] [IsAlgClosed L] (y : Spec (CommRingCat.of L) ⟶ S),
      {v : Spec (CommRingCat.of L) ⟶ G // v ≫ p = y} ≃
        MarkedFamilyIso (pullback.snd F.projection y) (pullback.snd F.projection y)
          (fibreMarks F y) (fibreMarks F y)) :
    IsOpen (actualPointedPrestableGeometricStabilitySet F) :=
  actualPointedPrestable_representedFiniteGeometricAutomorphismLocus_isOpen F p
    fun s L _ _ a ↦ (actualStabilizerResiduePointsEquiv p s a).trans
      (points L (a ≫ S.fromSpecResidueField s))

/-- Cartesian pullback along any map into the geometric stability locus has
finite automorphisms on its actual geometric fibres. -/
theorem actualPointedPrestable_stableBaseChange_of_range_subset {S T : Scheme.{0}} {g n : ℕ}
    (F : PointedPrestableFamily S g n) (b : T ⟶ S)
    (hb : Set.range b ⊆ actualPointedPrestableGeometricStabilitySet F) :
    HasFiniteGeometricAutomorphisms (cartesianPrestableFamily F b) := by
  intro L _ _ y
  let z := y ≫ b
  have hMem : z (IsLocalRing.closedPoint L) ∈ Set.range b :=
    ⟨y (IsLocalRing.closedPoint L), (Scheme.Hom.comp_apply y b _).symm⟩
  let m := cartesianMarks F.projection z F.marks F.section_eq
  let : Finite (MarkedFamilyIso (pullback.snd F.projection z) (pullback.snd F.projection z)
      m m) := hb hMem L z rfl
  let e := iteratedCartesianMarkedIso F.projection b y F.marks F.section_eq
  exact Finite.of_injective e.automorphismEquiv e.automorphismEquiv.injective

/-- The original Cartesian curve and ordered marks give a stable family on
every open contained in the geometric stability locus. -/
def actualPointedPrestable_stableFamilyOnOpen {S : Scheme.{0}} {g n : ℕ}
    (F : PointedPrestableFamily S g n) (U : S.Opens)
    (hU : (U : Set S) ⊆ actualPointedPrestableGeometricStabilitySet F) :
    StableMarkedCurveFamily U g n :=
  ⟨cartesianPrestableFamily F U.ι, actualPointedPrestable_stableBaseChange_of_range_subset F U.ι
    (by rwa [Scheme.Opens.range_ι])⟩

end WP.AlgebraicGeometry.MarkedCurves
