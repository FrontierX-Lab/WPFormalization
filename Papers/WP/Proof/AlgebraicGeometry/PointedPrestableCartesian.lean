import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFamilyCartesian
import Papers.WP.Proof.AlgebraicGeometry.NativeStructureCohomologyIso

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1
open WP.Geometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private def transportPrestableFieldFibre {E : Type} [Field E] {X Y : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of E)} {q : Y ⟶ Spec (CommRingCat.of E)}
    {g : ℕ} (b : PrestableFieldFibre q g) (e : X ≅ Y) (he : e.hom ≫ q = p) :
    PrestableFieldFibre p g := by
  letI : IsProper q := b.proper
  letI : Module.Finite E (nativeStructureCohomology q 1) := b.finiteH1
  let h := nativeStructureCohomologyIso p q e he 1
  refine {
    proper := ?_
    dimension := ?_
    constants := GroundSections.constants_bijective_of_iso e p q he b.constants
    finiteH1 := Module.Finite.of_surjective h.toLinearMap h.surjective
    genus := ?_
    nodal := ?_ }
  · rw [← he]
    infer_instance
  · rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]
    exact b.dimension
  · exact h.finrank_eq.symm.trans b.genus
  · exact atWorstNodal_transport e.symm p
      (by
        change e.inv ≫ p = q
        rw [← he, e.inv_hom_id_assoc])
      b.nodal

/-- An isomorphism over the original field transports all fibre data,
including the native cohomological genus and the node condition. -/
theorem prestableFieldFibre_of_iso {E : Type} [Field E] {X Y : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of E)} {q : Y ⟶ Spec (CommRingCat.of E)}
    {g : ℕ} (b : PrestableFieldFibre q g) (e : X ≅ Y) (he : e.hom ≫ q = p) :
    PrestableFieldFibre p g :=
  transportPrestableFieldFibre b e he

variable {S T : Scheme.{0}} {g n : ℕ}

private def cartesianSmoothSection (F : PointedPrestableFamily S g n) (f : T ⟶ S)
    (j : Fin n) :
    SmoothSectionNeighbourhood (pullback.snd F.projection f)
      (cartesianMarks F.projection f F.marks F.section_eq j) := by
  let p := F.projection
  let N := F.smoothMarks j
  let v := pullback.fst (pullback.fst p f) N.j
  letI : IsOpenImmersion N.j := N.open_j
  letI : Smooth (N.j ≫ p) := N.smooth
  have square : IsPullback (pullback.snd (pullback.fst p f) N.j) (v ≫ pullback.snd p f)
      (N.j ≫ p) f :=
    (IsPullback.of_hasPullback (pullback.fst p f) N.j).flip.paste_vert
      (IsPullback.of_hasPullback p f)
  let s := cartesianMarks p f F.marks F.section_eq j
  let lift : T ⟶ pullback (pullback.fst p f) N.j :=
    pullback.lift s (f ≫ N.sectionLift) (by
      rw [cartesianMarks_fst, Category.assoc, N.factor])
  exact {
    U := pullback (pullback.fst p f) N.j
    j := v
    open_j := inferInstance
    sectionLift := lift
    factor := pullback.lift_fst _ _ _
    smooth := MorphismProperty.of_isPullback (P := @Smooth) square inferInstance }

private theorem cartesianMarks_disjoint (F : PointedPrestableFamily S g n) (f : T ⟶ S) :
    Pairwise (fun i j => Disjoint (Set.range (cartesianMarks F.projection f F.marks F.section_eq i))
      (Set.range (cartesianMarks F.projection f F.marks F.section_eq j))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨y, hy⟩
  let p := F.projection
  let a := pullback.fst p f
  let s := cartesianMarks p f F.marks F.section_eq
  have hi := congrArg (fun k : T ⟶ F.curve => k x) (cartesianMarks_fst p f F.marks F.section_eq i)
  have hj := congrArg (fun k : T ⟶ F.curve => k y) (cartesianMarks_fst p f F.marks F.section_eq j)
  change a (s i x) = F.marks i (f x) at hi
  change a (s j y) = F.marks j (f y) at hj
  exact (Set.disjoint_left.mp (F.disjoint hij)) (a := a (s i x))
    ⟨f x, hi.symm⟩ ⟨f y, hj.symm.trans (congrArg a hy)⟩

/-- Pullback of the actual pointed prestable family retains its ordered marks
and uses the same native definition of genus on every field fibre. -/
def cartesianPrestableFamily (F : PointedPrestableFamily S g n) (f : T ⟶ S) :
    PointedPrestableFamily T g n := by
  letI : IsProper F.projection := F.proper
  letI : Flat F.projection := F.flat
  letI : LocallyOfFinitePresentation F.projection := F.lfp
  letI : GeometricallyConnected F.projection := F.connected
  letI : GeometricallyReduced F.projection := F.reduced
  exact {
    curve := pullback F.projection f
    projection := pullback.snd F.projection f
    proper := inferInstance
    flat := inferInstance
    lfp := inferInstance
    connected := inferInstance
    reduced := inferInstance
    geometricFibres E _ y := transportPrestableFieldFibre
      (F.geometricFibres E (y ≫ f)) (iteratedPullbackIso F.projection f y)
        (iteratedPullbackIso_snd F.projection f y)
    marks := cartesianMarks F.projection f F.marks F.section_eq
    section_eq := cartesianMarks_snd F.projection f F.marks F.section_eq
    disjoint := cartesianMarks_disjoint F f
    smoothMarks := cartesianSmoothSection F f }

/-- The Cartesian pullback of an actual stable marked family. -/
def cartesianStableFamily (F : StableMarkedCurveFamily S g n) (f : T ⟶ S) :
    StableMarkedCurveFamily T g n where
  prestable := cartesianPrestableFamily F.prestable f
  stable K _ _ y := cartesian_geometricAutomorphisms_finite F f K y

/-- Functorial on the isomorphisms of the actual ordered marked schemes. -/
def cartesianStableFamilyFunctor (f : T ⟶ S) :
    StableMarkedCurveFamily S g n ⥤ StableMarkedCurveFamily T g n where
  obj F := cartesianStableFamily F f
  map {F G} a := a.cartesian f F.prestable.section_eq G.prestable.section_eq
  map_id F := MarkedFamilyIso.cartesian_refl f F.prestable.section_eq
  map_comp {F G H} a b :=
    MarkedFamilyIso.cartesian_trans a b f F.prestable.section_eq
      G.prestable.section_eq H.prestable.section_eq

end WP.AlgebraicGeometry.MarkedCurves
