import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointAllFibreFiniteCoefficientModel
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassStableInvariants

/-! The stable family on the finite coefficient base has the same original Cartesian comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage WeierstrassProjective

private abbrev specRing (R : Type) [CommRing R] := Spec (CommRingCat.of R)

private def shortFieldFamily {K : Type} [Field K] [Algebra ℚ K] (a b : K) (h : a ≠ 0 ∨ b ≠ 0) :
    StableMarkedCurveFamily (specRing K) 1 1 := cubicStableMarkedCurveFamily K a b (by
  intro I hI hPair
  rcases h with ha | hb
  · exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I hPair.1 ha.isUnit)
  · exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I hPair.2 hb.isUnit))

private def identityMarkedFieldIso {K : Type} [Field K] {X : Scheme.{0}}
    (p : X ⟶ specRing K) (m : Fin 1 → (specRing K ⟶ X)) (hm : ∀ j, m j ≫ p = 𝟙 _) :
    MarkedFamilyIso (pullback.snd p (𝟙 _)) p (cartesianMarks p (𝟙 _) m hm) m where
  iso := asIso (pullback.fst p (𝟙 _))
  hom_over := pullback.condition.trans (Category.comp_id _)
  marks j := (cartesianMarks_fst p (𝟙 _) m hm j).trans (Category.id_comp _)

private theorem actualShortFieldFamily_prestable {K : Type} [Field K] [Algebra ℚ K]
    (a b : K) (h : a ≠ 0 ∨ b ≠ 0) : PrestableFieldFibre (toBase K a b) 1 := by
  let G := shortFieldFamily a b h
  let E := identityMarkedFieldIso G.prestable.projection G.prestable.marks G.prestable.section_eq
  exact prestableFieldFibre_of_iso (G.prestable.geometricFibres K (𝟙 _)) E.iso.symm E.symm.hom_over

private theorem actualShortFieldFamily_finiteMarkedAutomorphisms {K : Type}
    [Field K] [Algebra ℚ K] [IsAlgClosed K]
    (a b : K) (h : a ≠ 0 ∨ b ≠ 0) :
    Finite (MarkedFamilyIso (toBase K a b) (toBase K a b)
      (fun _ : Fin 1 => mark K a b) (fun _ => mark K a b)) := by
  let G := shortFieldFamily a b h
  let p := G.prestable.projection
  let m := G.prestable.marks
  let hm := G.prestable.section_eq
  let u := 𝟙 (specRing K)
  let E := identityMarkedFieldIso p m hm
  let : Finite (MarkedFamilyIso (pullback.snd p u) (pullback.snd p u)
      (cartesianMarks p u m hm) (cartesianMarks p u m hm)) := G.stable K u
  exact Finite.of_injective E.automorphismEquiv.symm E.automorphismEquiv.symm.injective

variable {A : Type} [CommRing A] [Algebra ℚ A] {Z : Scheme.{0}} (p : Z ⟶ specRing A)
  (m : Fin 1 → (specRing A ⟶ Z)) (hm : ∀ j, m j ≫ p = 𝟙 _)

private abbrev actualShortFieldModels := ∀ (K : Type) [Field K] (z : specRing K ⟶ specRing A),
  ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ Nonempty (MarkedFamilyIso (pullback.snd p z) (toBase K a b)
    (cartesianMarks p z m hm) (fun _ => mark K a b))

/-- The actual proper flat finite coefficient model with punctured short field fibres
itself carries all the original stable marked family conditions. -/
def actualStableOnePointFamilyOfShortFieldModels
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [GeometricallyReduced p] (hMark : ∀ j, Nonempty (SmoothSectionNeighbourhood p (m j)))
    (h : actualShortFieldModels p m hm) : StableMarkedCurveFamily (specRing A) 1 1 := by
  have hConnected : GeometricallyConnected p := ⟨
    geometrically_iff_of_isClosedUnderIsomorphisms.mpr (by
      intro K _ z
      obtain ⟨a, b, _, ⟨e⟩⟩ := h K z
      let : IsIntegral (projectiveCurve K a b) := projectiveCurve_isIntegral K a b
      exact e.iso.hom.homeomorph.connectedSpace_iff.mpr inferInstance)⟩
  let Q : PointedPrestableFamily (specRing A) 1 1 := {
    curve := Z
    projection := p
    proper := inferInstance
    flat := inferInstance
    lfp := inferInstance
    connected := hConnected
    reduced := inferInstance
    geometricFibres := fun K _ z => by
      let : Algebra ℚ K := ((Spec.preimage z).hom.comp (algebraMap ℚ A)).toAlgebra
      obtain ⟨a, b, hN, ⟨e⟩⟩ := h K z
      exact prestableFieldFibre_of_iso (actualShortFieldFamily_prestable a b hN) e.iso e.hom_over
    marks := m
    section_eq := hm
    disjoint := fun j k hjk => (hjk (Subsingleton.elim j k)).elim
    smoothMarks := fun j => (hMark j).some }
  refine ⟨Q, fun K _ _ z => ?_⟩
  let : Algebra ℚ K := ((Spec.preimage z).hom.comp (algebraMap ℚ A)).toAlgebra
  obtain ⟨a, b, hN, ⟨e⟩⟩ := h K z
  let : Finite (MarkedFamilyIso (toBase K a b) (toBase K a b)
      (fun _ : Fin 1 => mark K a b) (fun _ => mark K a b)) :=
    actualShortFieldFamily_finiteMarkedAutomorphisms a b hN
  exact Finite.of_injective e.automorphismEquiv e.automorphismEquiv.injective

/-- The original stable family over any complex algebra is the genuine marked
Cartesian pullback of a stable family over an actual Noetherian finite coefficient base. -/
theorem exists_actualStableOnePointFiniteCoefficientFamily
    (R : Type) [CommRing R] [Algebra ℂ R] (F : StableMarkedCurveFamily (specRing R) 1 1) :
    ∃ (v : Finset R) (G : StableMarkedCurveFamily (stageSpec ℂ R v) 1 1),
      Nonempty (F ≅ cartesianStableFamily G (baseMap ℂ R v)) := by
  obtain ⟨v, Z, p, E, m, hm, hP, hFlat, hFP, _, hRed, hOver, hRead, hSm, hField⟩ :=
    exists_actualStableOnePointAllFibreFiniteCoefficientModel R F
  let : IsProper p := hP
  let : Flat p := hFlat
  let : LocallyOfFinitePresentation p := hFP
  let : GeometricallyReduced p := hRed
  let A := affineFiniteCoefficientAlgebra ℂ R v
  let : Algebra ℚ A := ((algebraMap ℂ A).comp (algebraMap ℚ ℂ)).toAlgebra
  let G := actualStableOnePointFamilyOfShortFieldModels p m hm hSm hField
  let e : F ⟶ cartesianStableFamily G (baseMap ℂ R v) :=
    actualMarkedIso_from_scalarComparison (baseMap ℂ R v) p F.prestable.projection E hOver
      F.prestable.marks F.prestable.section_eq m hm hRead
  exact ⟨v, G, ⟨asIso e⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
