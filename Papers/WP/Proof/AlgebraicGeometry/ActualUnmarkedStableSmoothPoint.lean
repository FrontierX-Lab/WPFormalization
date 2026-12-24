import Papers.WP.Proof.AlgebraicGeometry.ActualStablePoleTupleLift

/-! One auxiliary smooth mark on the actual unmarked stable curve over a
faithfully flat local extension. Forgetting the mark preserves the original curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open WP.Geometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] {g : ℕ}

private theorem residueSmoothPoint {S X : Scheme.{0}} (q : X ⟶ S)
    [Flat q] [LocallyOfFinitePresentation q] (y : S) (z : q.fiber y)
    (hs : ((q.fiberToSpecResidueField y).stalkMap z).hom.FormallySmooth) :
    q.fiberι y z ∈ q.smoothLocus := by
  suffices h : ∀ (x : X) (u : S) (a : q.fiber u), q.fiberι u a = x →
      ((q.fiberToSpecResidueField u).stalkMap a).hom.FormallySmooth → x ∈ q.smoothLocus from
    h _ _ z rfl hs
  intro x u a ha h
  have hxu : q x = u := by
    rw [← ha, ← Scheme.Hom.comp_apply, Scheme.Hom.fiber_fac, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  subst u
  have he : a = q.asFiber x := by
    apply (q.fiberι (q x)).isEmbedding.injective
    rw [ha, Scheme.Hom.fiberι_asFiber]
  subst a
  exact mem_smoothLocus_of_mem_residue_fibre_smoothLocus q x h

private theorem exists_smoothPoint_above_closedPoint
    (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g 0) :
    letI := F.lfp
    ∃ x : F.curve, F.projection x = closedPoint R ∧ x ∈ F.projection.smoothLocus := by
  let q := F.projection
  let S := Spec (CommRingCat.of R)
  let y := closedPoint R
  let k := S.residueField y
  let r := S.fromSpecResidueField y
  let : Flat q := F.flat
  let : LocallyOfFinitePresentation q := F.lfp
  let : GeometricallyConnected q := F.connected
  let : ConnectedSpace ↥(q.fiber y) :=
    pullback_of_geometrically GeometricallyConnected.geometrically_connectedSpace k r
  let a : q.fiber y := Classical.choice inferInstance
  let Z := irreducibleComponent a
  have hZ : Z ∈ irreducibleComponents (q.fiber y) :=
    irreducibleComponent_mem_irreducibleComponents a
  let z := hZ.1.genericPoint
  have hg := hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
  have hs := actualNodal_componentGenericPoint_mem_smoothLocus (pullback.snd q r)
    (F.geometricFibres k r).nodal hZ hg
  refine ⟨q.fiberι y z, ?_, residueSmoothPoint q y z hs⟩
  change q (q.fiberι y z) = y
  rw [← Scheme.Hom.comp_apply, Scheme.Hom.fiber_fac, Scheme.Hom.comp_apply,
    Scheme.fromSpecResidueField_apply]

private def tautologicalSmoothMark {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFinitePresentation q] (x : X) (hx : x ∈ q.smoothLocus) :
    SmoothSectionNeighbourhood (pullback.snd q (actualClosedFibreStalkBase q x))
      (actualClosedFibreStalkSection q x) := by
  let W := q.smoothLocus
  let t := actualClosedFibreStalkBase q x
  let i := pullback.fst q t
  let v := pullback.fst i W.ι
  let : Smooth (W.ι ≫ q) := by
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    ext z
    exact ⟨fun _ => trivial, fun _ => z.property⟩
  have square : IsPullback (pullback.snd i W.ι) (v ≫ pullback.snd q t) (W.ι ≫ q) t :=
    (IsPullback.of_hasPullback i W.ι).flip.paste_vert (IsPullback.of_hasPullback q t)
  have hr : Set.range (X.fromSpecStalk x) ⊆ Set.range W.ι := by
    rintro _ ⟨z, rfl⟩
    have h : X.fromSpecStalk x z ∈ W :=
      (specializes_closedPoint z).mem_open ((X.fromSpecStalk x) ⁻¹ᵁ W).isOpen
        (by
          change X.fromSpecStalk x (closedPoint (X.presheaf.stalk x)) ∈ W
          rw [Scheme.fromSpecStalk_closedPoint]
          exact hx)
    exact ⟨⟨_, h⟩, rfl⟩
  let l := IsOpenImmersion.lift W.ι (X.fromSpecStalk x) hr
  have he : actualClosedFibreStalkSection q x ≫ i = l ≫ W.ι :=
    (actualClosedFibreStalkSection_fst q x).trans (IsOpenImmersion.lift_fac _ _ hr).symm
  exact {
    U := pullback i W.ι
    j := v
    open_j := inferInstance
    sectionLift := pullback.lift (actualClosedFibreStalkSection q x) l he
    factor := pullback.lift_fst _ _ _
    smooth := MorphismProperty.of_isPullback (P := @Smooth) square inferInstance }

private def addStableSmoothMark {S : Scheme.{0}} (G : StableMarkedCurveFamily S g 0)
    (s : S ⟶ G.prestable.curve) (hs : s ≫ G.prestable.projection = 𝟙 _)
    (hSm : SmoothSectionNeighbourhood G.prestable.projection s) :
    StableMarkedCurveFamily S g 1 := by
  let F : PointedPrestableFamily S g 1 := {
    curve := G.prestable.curve
    projection := G.prestable.projection
    proper := G.prestable.proper
    flat := G.prestable.flat
    lfp := G.prestable.lfp
    connected := G.prestable.connected
    reduced := G.prestable.reduced
    geometricFibres := G.prestable.geometricFibres
    marks := fun _ => s
    section_eq := fun _ => hs
    disjoint := fun _ _ h => (h (Subsingleton.elim _ _)).elim
    smoothMarks := fun _ => hSm }
  refine ⟨F, ?_⟩
  intro K _ _ y
  let p := pullback.snd G.prestable.projection y
  let A := fibreMarks G.prestable y
  let B := fibreMarks F y
  let forget : MarkedFamilyIso p p B B → MarkedFamilyIso p p A A :=
    fun e => ⟨e.iso, e.hom_over, fun i => Fin.elim0 i⟩
  let : Finite (MarkedFamilyIso p p A A) := G.stable K y
  exact Finite.of_injective forget fun _ _ h =>
    MarkedFamilyIso.ext_iso (congrArg (fun e : MarkedFamilyIso p p A A => e.iso) h)

/-- The single new mark is constructed on a faithfully flat local
base extension. The underlying family is the original Cartesian curve. -/
theorem exists_actualStableUnmarked_pointedLocalCover
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 0) :
    ∃ (T : CommRingCat.{0}) (_ : IsLocalRing T) (t : Spec T ⟶ Spec (CommRingCat.of R)),
      (Spec.preimage t).hom.FaithfullyFlat ∧
      ∃ (G : StableMarkedCurveFamily (Spec T) g 1)
        (e : pullback F.prestable.projection t ≅ G.prestable.curve),
        e.hom ≫ G.prestable.projection = pullback.snd F.prestable.projection t := by
  let q := F.prestable.projection
  let : Flat q := F.prestable.flat
  let : LocallyOfFinitePresentation q := F.prestable.lfp
  obtain ⟨x, hx, hsm⟩ := exists_smoothPoint_above_closedPoint F.prestable
  let t := actualClosedFibreStalkBase q x
  let s := actualClosedFibreStalkSection q x
  let G := addStableSmoothMark (cartesianStableFamily F t) s
    (actualClosedFibreStalkSection_snd q x) (tautologicalSmoothMark q x hsm)
  exact ⟨F.prestable.curve.presheaf.stalk x, inferInstance, t,
    actualClosedFibreStalkBase_faithfullyFlat q x hx, G, Iso.refl _, Category.id_comp _⟩

end WP.AlgebraicGeometry.MarkedCurves
