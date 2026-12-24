import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointStableIrreducible
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierChart

/-! Integral genus-one curves on the original stable one-pointed groupoid over a field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 2100000 in
-- Both projections of the original marked Cartesian square are used.
/-- The actual family is smooth of relative dimension one at its original field marking. -/
theorem actualStableMark_smoothAt_overField {K : Type} [Field K] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g n) (k : Fin n)
    (x : Spec (CommRingCat.of K)) :
    SmoothAt F.prestable.projection (F.prestable.marks k x) := by
  obtain ⟨C⟩ := stableMarkedAffineSectionChart_exists F k x
  let R := Γ(Spec (CommRingCat.of K), C.baseOpen)
  let A := C.ring
  let j := C.baseAffine.fromSpec
  let p := F.prestable.projection
  let G := cartesianStableFamily F j
  let : Algebra R A := C.ground.hom.toAlgebra
  let : Algebra.IsStandardSmooth R A := C.standardSmooth
  let sectionMap : A →ₐ[R] R := {
    C.sectionRing.hom with
    commutes' r := congrArg (fun m : R ⟶ R => m r) C.sectionRing_ground }
  let v : Spec A ⟶ G.prestable.curve :=
    pullback.lift C.intoCurve (Spec.map C.ground) C.intoCurve_ground
  have hv₀ : v ≫ pullback.fst p j = C.intoCurve := pullback.lift_fst _ _ _
  have hv₁ : v ≫ pullback.snd p j = Spec.map C.ground := pullback.lift_snd _ _ _
  let : IsOpenImmersion (v ≫ pullback.fst p j) := hv₀.symm ▸ C.open_intoCurve
  let : IsOpenImmersion v := IsOpenImmersion.of_comp v (pullback.fst p j)
  have hs : Spec.map C.sectionRing ≫ v = G.prestable.marks k := by
    apply pullback.hom_ext
    · rw [Category.assoc, hv₀, C.intoCurve_mark]
      exact (cartesianMarks_fst p j F.prestable.marks F.prestable.section_eq k).symm
    · rw [Category.assoc, hv₁, ← Spec.map_comp, C.sectionRing_ground, Spec.map_id R]
      exact (G.prestable.section_eq k).symm
  let x₀ := C.baseAffine.isoSpec.hom ⟨x, C.point_mem⟩
  obtain ⟨_, _, _, _, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := R) (S := A)
  let : Algebra.IsStandardSmoothOfRelativeDimension P.dimension R A :=
    P.isStandardSmoothOfRelativeDimension rfl
  have hDim := stableMarkedAffineChart_relativeDimension_eq_one (d := P.dimension)
    sectionMap G k v x₀ hv₁ hs
  let : Algebra.IsStandardSmoothOfRelativeDimension 1 R A :=
    hDim ▸ P.isStandardSmoothOfRelativeDimension rfl
  let : SmoothOfRelativeDimension 1 (Spec.map C.ground) := by
    apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr inferInstance)
  let : SmoothOfRelativeDimension 0 j := inferInstance
  let a := Spec.map C.sectionRing x₀
  have hx : j x₀ = x := by
    change (C.baseAffine.isoSpec.hom ≫ C.baseAffine.fromSpec) ⟨x, C.point_mem⟩ = x
    exact congrArg (fun f : C.baseOpen.toScheme ⟶ Spec (CommRingCat.of K) =>
      f ⟨x, C.point_mem⟩) C.baseAffine.isoSpec_hom_fromSpec
  have ha : C.intoCurve a = F.prestable.marks k x :=
    (congrArg (fun t : Spec R ⟶ F.prestable.curve => t x₀) C.intoCurve_mark).trans
      (congrArg (F.prestable.marks k) hx)
  refine ⟨Spec A, C.intoCurve, C.open_intoCurve, a, ha, ?_⟩
  rw [C.intoCurve_ground]
  exact add_zero 1 ▸ inferInstanceAs (SmoothOfRelativeDimension (1 + 0) (Spec.map C.ground ≫ j))

set_option maxHeartbeats 2200000 in
-- This uses the original identity fibre and its marked stability group.
/-- Over the original algebraically closed field, the curve of a
stable genus-one family with one marking is integral. -/
theorem actualStableOnePointField_isIntegral {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) 1 1) : IsIntegral F.prestable.curve := by
  let q := F.prestable.projection
  let i : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K) := 𝟙 _
  let Y := pullback q i
  let E := asIso (pullback.fst q i)
  let p := pullback.snd q i
  let B := F.prestable.geometricFibres K i
  let s := fibreMarks F.prestable i
  let : IsProper p := B.proper
  let : GeometricallyReduced q := F.prestable.reduced
  let : GeometricallyConnected q := F.prestable.connected
  let : IsReduced Y :=
    GeometricallyReduced.geometrically_isReduced i _ _ (IsPullback.of_hasPullback q i)
  let : ConnectedSpace ↥Y :=
    GeometricallyConnected.geometrically_connectedSpace i _ _ (IsPullback.of_hasPullback q i)
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace ↥Y := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian Y := ⟨⟩
  let : Finite (MarkedFamilyIso p p s s) := F.stable K i
  let : Fintype (IrreducibleComponent Y) :=
    (finite_irreducibleComponents_of_isNoetherian (X := Y)).fintype
  let : Nonempty (IrreducibleComponent Y) :=
    ⟨⟨irreducibleComponent (Classical.choice (inferInstance : Nonempty ↥Y)),
      irreducibleComponent_mem_irreducibleComponents _⟩⟩
  let m := Fintype.card (IrreducibleComponent Y)
  have hm : 0 < m := Fintype.card_pos
  let n := m - 1
  have hn : n + 1 = m := Nat.sub_add_cancel hm
  let e : Fin (n + 1) ≃ IrreducibleComponent Y := (finCongr hn).trans (Fintype.equivFin _).symm
  have hs (k : Fin 1) : s k ≫ p = 𝟙 _ := pullback.lift_snd _ _ _
  have hMark (k : Fin 1) : s k ≫ E.hom = F.prestable.marks k := by
    rw [show s k ≫ E.hom = i ≫ F.prestable.marks k by exact pullback.lift_fst _ _ _]
    exact Category.id_comp _
  have hOver : E.inv ≫ p = q := by
    have h : E.hom ≫ q = p := (pullback.condition (f := q) (g := i)).trans (Category.comp_id _)
    rw [← h, Iso.inv_hom_id_assoc]
  let x := IsLocalRing.closedPoint K
  obtain ⟨U, f, hf, u, hu, hU⟩ := actualStableMark_smoothAt_overField F 0 x
  let : IsOpenImmersion f := hf
  have hSmooth : SmoothAt p (s 0 x) := by
    refine ⟨U, f ≫ E.inv, inferInstance, u, ?_, ?_⟩
    · apply E.hom.isOpenEmbedding.injective
      change ((f ≫ E.inv) ≫ E.hom) u = (s 0 ≫ E.hom) x
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, hMark, hu]
    · rwa [Category.assoc, hOver]
  let : IsIntegral Y :=
    (actualOnePointStable_integral_and_normalizedGenus p e s hs
      B.nodal B.dimension.le hSmooth B.genus).1
  exact IsIntegral.of_isIso E.hom

end WP.AlgebraicGeometry.MarkedCurves
