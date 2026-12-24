import Papers.WP.Proof.AlgebraicGeometry.ActualNodalClosedIntersection
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalComponentSpecialPointBound
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexTrinionSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroTrinionFieldClassification
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionGeometricFieldDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualLocallyNoetherianTrinionClassification
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! Finite automorphisms imply the original component stability criterion
on the actual geometric fibre once its components are identified as lines. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.Geometry.Prestable
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} {n g : ℕ}

private abbrev FieldPoint := Spec (CommRingCat.of K) ⟶ projectiveLine K

/-- For a genuine closed projective-line component of the actual
prestable field fibre, finite original marked automorphisms give the
lower bound on its actual set of marked and attaching points. -/
theorem actualClosedLineComponent_specialPoints_ge_three [IsNoetherian X] [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q g)
    (s : Fin n → (Spec (CommRingCat.of K) ⟶ X)) (hs : ∀ m, s m ≫ q = 𝟙 _)
    [Finite (MarkedFamilyIso q q s s)] (Z : Set X) (hZ : Z ∈ irreducibleComponents X)
    (j : projectiveLine K ⟶ X) [IsClosedImmersion j]
    (hOver : j ≫ q = lineStructureMorphism K) (hRange : Set.range j = Z) :
    3 ≤ (componentSpecialSet s Z j).encard := by
  classical
  let l := otherComponentsι Z
  let W := pullback j l
  let i := pullback.fst j l
  let k := pullback.snd j l
  let : IsReduced (projectiveLine K) := WP.Geometry.ProjectiveLineGeometry.projectiveLine_reduced K
  obtain ⟨p, hp, hColimit⟩ :=
    actualNodal_closedComponentIntersection_rationalPoints_isColimit q F Z hZ j hRange
  let : Finite ↥W := finite_closedComponent_intersection q F Z hZ j hRange
  let : Fintype ↥W := Fintype.ofFinite _
  let onComponent := {m : Fin n // ∃ t : FieldPoint, t ≫ j = s m}
  let markPoint (m : onComponent) : FieldPoint := m.property.choose
  let attach (v : W) : FieldPoint := p v ≫ i
  let S : Finset (FieldPoint (K := K)) :=
    Finset.univ.image attach ∪ Finset.univ.image markPoint
  have hAttach (v : W) : attach v ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))
  have hMark (m : onComponent) : markPoint m ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp))
  have hGround (t : FieldPoint) (ht : t ∈ S) : t ≫ lineStructureMorphism K = 𝟙 _ := by
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
      change (p v ≫ i) ≫ _ = _
      rw [Category.assoc, ← hOver]
      exact hp v
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h
      change m.property.choose ≫ _ = _
      rw [← hOver, ← Category.assoc, m.property.choose_spec, hs]
  have hCover : Set.range j ∪ Set.range l = Set.univ := by
    rw [hRange, range_otherComponentsι, Set.eq_univ_iff_forall]
    intro x
    have hx : x ∈ ⋃₀ irreducibleComponents X := by rw [sUnion_irreducibleComponents]; trivial
    obtain ⟨Y, hY, hxY⟩ := hx
    by_cases h : Y = Z
    · exact Or.inl (h ▸ hxY)
    · exact Or.inr ⟨Y, hY, h, hxY⟩
  let z := IsLocalRing.closedPoint K
  have hAllMarks (m : Fin n) : (∃ t ∈ S, t ≫ j = s m) ∨
      ∃ t : Spec (CommRingCat.of K) ⟶ otherComponentsSubscheme Z, t ≫ l = s m := by
    have hm : s m z ∈ Set.range j ∪ Set.range l := hCover.symm ▸ Set.mem_univ _
    let : IsClosedImmersion (s m) := isClosedImmersion_of_comp_eq_id q (s m) (hs m)
    have hr (d : Set X) (hd : s m z ∈ d) : Set.range (s m) ⊆ d := by
      rintro _ ⟨c, rfl⟩
      rw [Subsingleton.elim c z]
      exact hd
    rcases hm with left | right
    · obtain ⟨t, ht⟩ := reducedClosedImmersion_exists_lift_of_range_subset (s m) j (hr _ left)
      let a : onComponent := ⟨m, t, ht⟩
      exact Or.inl ⟨markPoint a, hMark a, a.property.choose_spec⟩
    · exact Or.inr (reducedClosedImmersion_exists_lift_of_range_subset (s m) l (hr _ right))
  let : IsIso (Sigma.desc p) := (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc _).mp hColimit
  let e := asIso (Sigma.desc p)
  have he : e.hom ≫ i = Sigma.desc attach := by
    apply Sigma.hom_ext
    intro v
    change Sigma.ι _ v ≫ (Sigma.desc p ≫ i) = _
    rw [← Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
  have hc := actualRationalComponent_specialPoints_card_ge_three K q s i k j l
    (closedComponent_isPushout_with_otherComponents Z j hRange) hOver S hGround attach hAttach e he
    hAllMarks
  have hInto (t : FieldPoint) (ht : t ∈ S) : t z ∈ componentSpecialSet s Z j := by
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
      change j (attach v z) ∈ markedSet s ∪ otherComponentSet Z
      right
      rw [← range_otherComponentsι Z]
      exact ⟨k (p v z), (congrArg (fun m : W ⟶ X => m (p v z))
        (pullback.condition (f := j) (g := l))).symm⟩
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h
      change j (markPoint m z) ∈ markedSet s ∪ otherComponentSet Z
      exact Or.inl ⟨m.val, z, (congrArg (fun m : Spec (CommRingCat.of K) ⟶ X => m z)
        m.property.choose_spec).symm⟩
  let readout (t : S) : componentSpecialSet s Z j := ⟨t.val z, hInto t.val t.property⟩
  have hinj : Function.Injective readout := by
    intro t t' h
    apply Subtype.ext
    let : Smooth (lineStructureMorphism K) := originalProjectiveLine_smooth K
    exact ext_of_apply_closedPoint_eq (lineStructureMorphism K)
      (hGround t.val t.property) (hGround t'.val t'.property) (congrArg Subtype.val h)
  have hCount : (S : Set (FieldPoint (K := K))).encard ≤ (componentSpecialSet s Z j).encard :=
    ENat.card_le_card_of_injective hinj
  rw [Set.encard_coe_eq_coe_finsetCard] at hCount
  exact (show (3 : ENat) ≤ S.card by exact_mod_cast hc).trans hCount

/-- If the actual components of this genuine stable geometric fibre
are projective lines, finite marked automorphisms imply component stability. -/
theorem actualField_rationalComponentStable_of_closedLineComponents [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q g)
    (s : Fin n → (Spec (CommRingCat.of K) ⟶ X)) (hs : ∀ m, s m ≫ q = 𝟙 _)
    [Finite (MarkedFamilyIso q q s s)]
    (hComponents : ∀ Z ∈ irreducibleComponents X, ∃ j : projectiveLine K ⟶ X,
      IsClosedImmersion j ∧ j ≫ q = lineStructureMorphism K ∧ Set.range j = Z) :
    RationalComponentStable q s := by
  let : IsProper q := F.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  intro Z hZ
  obtain ⟨j, hClosed, hOver, hRange⟩ := hComponents Z hZ
  let : IsClosedImmersion j := hClosed
  exact ⟨j, hClosed, hOver, hRange,
    actualClosedLineComponent_specialPoints_ge_three q F s hs Z hZ j hOver hRange⟩

omit [IsAlgClosed K] in
private theorem exists_markedIso_of_closedWholeLine [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) (s : Fin 3 → (Spec (CommRingCat.of K) ⟶ X))
    (hs : ∀ m, s m ≫ q = 𝟙 _) (hDistinct : Function.Injective s)
    (j : projectiveLine K ⟶ X) [IsClosedImmersion j] (hOver : j ≫ q = lineStructureMorphism K)
    (hRange : Set.range j = Set.univ) :
    Nonempty (MarkedFamilyIso q (lineStructureMorphism K) s
      (WP.Geometry.ProjectiveLineSpecialPoints.specialPoint K)) := by
  let : Surjective j := ⟨Set.range_eq_univ.mp hRange⟩
  let : IsIso j := isIso_of_isClosedImmersion_of_surjective j
  let J := asIso j
  have hInv : J.inv ≫ lineStructureMorphism K = q := by
    rw [← hOver]
    exact J.inv_hom_id_assoc _
  let t (i : Fin 3) := s i ≫ J.inv
  have ht (i : Fin 3) : t i ≫ lineStructureMorphism K = 𝟙 _ := by
    dsimp only [t]
    rw [Category.assoc, hInv, hs]
  obtain ⟨E, ⟨hGround, hMarks⟩, _⟩ :=
    WP.Geometry.ProjectiveLineSpecialPoints.original_projectiveLine_three_point_normalization K t ht
      (fun _ _ h => hDistinct ((cancel_mono J.inv).mp h))
  refine ⟨⟨J.symm.trans E, ?_, ?_⟩⟩
  · change (J.inv ≫ E.hom) ≫ lineStructureMorphism K = q
    rw [Category.assoc, hGround, hInv]
  · intro i
    change s i ≫ J.inv ≫ E.hom = _
    rw [← Category.assoc]
    exact hMarks i

/-- In genus zero with three marks, the actual stable groupoid's finite
automorphism condition implies component stability on every field fibre
once the original geometric components are identified as closed projective lines. -/
theorem actualTrinion_geometricComponentStable_of_closedGeometricLines {S : Scheme.{0}}
    (y : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S 0 3)
    (h : ∀ (L : Type) [Field L] [IsAlgClosed L] (z : Spec (CommRingCat.of L) ⟶ S)
      (Z : Set ↥(pullback F.prestable.projection z)),
      Z ∈ irreducibleComponents ↥(pullback F.prestable.projection z) →
      ∃ j : projectiveLine L ⟶ pullback F.prestable.projection z,
        IsClosedImmersion j ∧ j ≫ pullback.snd F.prestable.projection z = lineStructureMorphism L ∧
          Set.range j = Z) : GeometricComponentStable F.prestable := by
  apply geometricComponentStable_of_actualTrinion_algClosedFibreIso y F.prestable
  intro L _ _ z
  let X := pullback F.prestable.projection z
  let p := pullback.snd F.prestable.projection z
  let s := WP.Geometry.ComponentStability.fibreMarks F.prestable L z
  let G := cartesianPrestableFamily F.prestable z
  let : Finite (MarkedFamilyIso p p s s) := F.stable L z
  let : GeometricallyReduced F.prestable.projection := F.prestable.reduced
  let : IsReduced X := GeometricallyReduced.geometrically_isReduced z _ _
    (IsPullback.of_hasPullback _ _)
  have hStable := actualField_rationalComponentStable_of_closedLineComponents p
    (F.prestable.geometricFibres L z) s G.section_eq (h L z)
  let : IrreducibleSpace ↥X := actual_genusZero_rationalStable_trinion_irreducible
    (F.prestable.geometricFibres L z) hStable
  have hComp : (Set.univ : Set X) ∈ irreducibleComponents X := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.mem_singleton _
  obtain ⟨j, hj, hjOver, hjRange⟩ := h L z _ hComp
  let : IsClosedImmersion j := hj
  have hDistinct : Function.Injective s := by
    intro a b hab
    by_contra hne
    exact (Set.disjoint_left.mp (G.disjoint hne))
      (Set.mem_range_self (IsLocalRing.closedPoint L))
      ⟨IsLocalRing.closedPoint L, (congrArg
        (fun t : Spec (CommRingCat.of L) ⟶ X => t (IsLocalRing.closedPoint L)) hab).symm⟩
  exact exists_markedIso_of_closedWholeLine p s G.section_eq hDistinct j hjOver hjRange

/-- Over a locally Noetherian complex base, closed projective-line
components on the actual geometric fibres yield the unique ordered marked
isomorphism from the original stable family to the relative line. -/
@[instance_reducible] def actualLocallyNoetherianTrinionMarkedIso_of_closedGeometricLines
    {S : Scheme.{0}} [IsLocallyNoetherian S] (y : S ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily S 0 3)
    (h : ∀ (L : Type) [Field L] [IsAlgClosed L] (z : Spec (CommRingCat.of L) ⟶ S)
      (Z : Set ↥(pullback F.prestable.projection z)),
      Z ∈ irreducibleComponents ↥(pullback F.prestable.projection z) →
      ∃ j : projectiveLine L ⟶ pullback F.prestable.projection z,
        IsClosedImmersion j ∧ j ≫ pullback.snd F.prestable.projection z = lineStructureMorphism L ∧
          Set.range j = Z) :
    Unique (MarkedFamilyIso F.prestable.projection (pullback.snd (lineStructureMorphism ℂ) y)
      F.prestable.marks (WP.Geometry.RelativeP1.originalRelativeMark ℂ y)) :=
  actualLocallyNoetherianTrinionMarkedIso_unique
    ⟨F.prestable, actualTrinion_geometricComponentStable_of_closedGeometricLines y F h⟩ ℂ y

end WP.AlgebraicGeometry.MarkedCurves
