import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCofiniteOriginalWindowCut
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkingAmbientBinding
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualSignedMarkedCuspAtlas
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualMarkedOrderedCutCatalogue
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWeilPeterssonCohomologicalComparison
import Papers.WP.Proof.Local.WeilPetersson.ActualMarkedCofiniteSourceGenus
import Papers.WP.Proof.Local.WeilPetersson.ActualStableCofiniteWPSource
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualPositiveMarkedCuspReadout
import Papers.WP.Proof.External.ShortFillingGeometry
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualNativeWPOrderedCutPieces

/-! The canonical total WP moduli family carries the genuine hyperbolic
curve geometry on its own all-cusp slice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.Combinatorics.StableCutData
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP (actualZeroSliceIdentification cofiniteCoordinatesOfActualZeroSlice
  actual_cofinite_orbifold_charts_of_zero_slice)
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativeQuotient
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.Geometry.HyperbolicCusps
open WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof

/-- On each stable canonical WP zero slice, choose a measurable original
cofinite marking and its actual labelled cusp atlas. The marking projects
to exactly the given canonical moduli point. -/
theorem exists_actual_WP_stable_curve_source (g n : ℕ) (st : Stable g n) :
    let L : Fin n → ℝ := fun _ => 0
    let hL : ∀ i, 0 ≤ L i := fun _ => le_rfl
    let P := actualWPPeripheral g n st
    let z := (actualZeroSliceIdentification P).moduli
    ∃ (s : actualWPModuli g n L → FN.MarkedRepresentation P)
      (C : ∀ x, LabelledCuspGeometry (FN.markedImage (s x)) n),
      Measurable s ∧
      (∀ x, FN.toUnmarkedClass (s x) = z (actualWPStableModuliEquiv g n L st hL x)) ∧
      ∀ x j, (C x).peripheral.generator j = (markedImagePeripheral (s x)).generator j ∨
        (C x).peripheral.generator j = ((markedImagePeripheral (s x)).generator j)⁻¹ := by
  intro L hL P z
  let M := actualGeometricMarkingGroup P
  let F := actualWPStableFN g n st L hL
  let ν := actualWPStableMeasure g n st L hL
  let e := z.toMeasurableEquiv
  let μ := ν.map e
  obtain ⟨O⟩ := actualWPStableMeasure_orbifold g n st L hL
  have hO : Nonempty (OrbifoldMeasureCharts P (cofiniteCoordinatesOfActualZeroSlice F) M
      (actualInversePrecompositionAction P M) (MeasurableEquiv.refl _) μ) := by
    apply actual_cofinite_orbifold_charts_of_zero_slice F M (MeasurableEquiv.refl _) μ
    change BorderedWP.OrbifoldMeasureCharts P F M
      (BorderedWP.actualBorderedInversePrecompositionAction P L M) (μ.map e.symm)
    rw [show μ.map e.symm = ν from e.symm.map_map_symm]
    exact O
  obtain ⟨O₀⟩ := hO
  obtain ⟨σ,hσ,hσq⟩ := exists_measurable_marked_section_of_charts P
    (actualInversePrecompositionAction P M) (cofiniteCoordinatesOfActualZeroSlice F)
    (MeasurableEquiv.refl _) O₀
  obtain ⟨τ,hτ,hτq⟩ := exists_continuous_cofinite_marked_representative P
  let d := e ∘ actualWPStableModuliEquiv g n L st hL
  let s := τ ∘ σ ∘ d
  choose C hC using fun x : actualWPModuli g n L => exists_actual_signed_marked_cusp_atlas (s x)
  refine ⟨s,C,hτ.measurable.comp (hσ.comp (e.measurable.comp
    (actualWPStableModuliEquiv g n L st hL).measurable)),?_,hC⟩
  intro x
  change forgetMarking P (toMarkedClass (τ (σ (d x)))) = d x
  rw [hτq,hσq]

def projectedOriginalCurveSimple (B : BorderedGeometry.{0, 0})
    (c : B.curves.Primitive) : Prop :=
  InjOn (B.surface.project ∘ (B.curves.representative c).axis) (Ico 0 (B.curves.length c))

/-- The actual quotient, primitive catalogue and labelled cuts on a single WP sample space. -/
structure CofiniteWPCurveData (X : Type) [MeasurableSpace X] (g n : ℕ) where
  model : X → BorderedGeometry.{0, 0}
  complete : ∀ x, (model x).surface.domain = univ
  cusped : ∀ x, (model x).boundaries = 0
  topology : ∀ x, (model x).genus = g ∧ (model x).cusps = n
  planarSide : ∀ {x}, (model x).curves.Primitive → Option (Finset (Fin n))
  planarGeometry : ∀ {x} (c : (model x).curves.Primitive) S,
    planarSide c = some S → projectedOriginalCurveSimple (model x) c ∧ 2 ≤ S.card
  measurable_primitiveCount : ∀ L, Measurable (fun x =>
    Nat.card {c : (model x).curves.Primitive // (model x).curves.length c ≤ L})
  measurable_planarCount : ∀ k L, Measurable (fun x =>
    Nat.card {c : (model x).curves.Primitive //
      (model x).curves.length c ≤ L ∧
        ∃ S : Finset (Fin n), planarSide c = some S ∧ S.card = k})
  orderedCut : ∀ {r : ℕ} (x : X) (κ : Fin r → (model x).curves.Primitive),
    Injective κ → (∀ i, projectedOriginalCurveSimple (model x) (κ i)) →
    (∀ i j, i ≠ j →
      Disjoint ((model x).curves.trace (κ i)) ((model x).curves.trace (κ j))) →
    {D : Raw g n r // 0 < g → ∀ i S, planarSide (κ i) = some S ↔ D.val.PlanarSide i S}
  realizeCut : ∀ {r : ℕ} (x : X) (κ : Fin r → (model x).curves.Primitive)
    (hi : Injective κ) (hs : ∀ i, projectedOriginalCurveSimple (model x) (κ i))
    (hd : ∀ i j, i ≠ j →
      Disjoint ((model x).curves.trace (κ i)) ((model x).curves.trace (κ j)))
    (D : MulticurveCutData n r),
    (orderedCut x κ hi hs hd).val.val.Isomorphism D → ActualCutPieces (model x) κ D
  regularity : ∀ x, DeckRegularity (model x).surface
  cofinite : ∀ x, IsCofinite (sourceGroup (model x).surface (regularity x))
  area : ∀ x, SourceAreaCompatibility (model x).surface (complete x) (regularity x)
    (quotientGeometrySpecification (sourceGroup (model x).surface (regularity x)))
  measurableGroup : Measurable (fun x =>
    (sourceGroup (model x).surface (regularity x)).val)

private def actualWPStableFixedCurveData (g n : ℕ) (st : Stable g n) :
    CofiniteWPCurveData (actualWPModuli g n (fun _ => 0)) g n := by
  let hSource := exists_actual_WP_stable_curve_source g n st
  let s := hSource.choose
  let C := hSource.choose_spec.choose
  let hs := hSource.choose_spec.choose_spec.1
  let hC := hSource.choose_spec.choose_spec.2.2
  let R := actualWPReference g n st
  let D := actualWPPants g n st
  let l := surfaceLift R.val
  let : DiscreteTopology l.group := lift_discrete (Deck R.val) l
  let : IsCancelSMul (Deck R.val) ℍ :=
    native_free_of_torsionFree (Deck R.val) R.val.property.2
  let : IsCancelSMul l.group ℍ := lift_free (Deck R.val) l
  let B (x : actualWPModuli g n (fun _ => 0)) :=
    actualCofiniteQuotientSource (cofiniteMarkedImage (s x)) (C x)
  let p (x : actualWPModuli g n (fun _ => 0)) :=
    actualCofiniteCurvePlanarSide (g := g) l (s x) (C x)
  refine {
    model := B
    complete := fun _ => rfl
    cusped := fun x => actualCofiniteQuotientSource_boundaries (cofiniteMarkedImage (s x)) (C x)
    topology := fun x => ⟨actual_marked_cofiniteQuotientSource_genus D (s x) (C x),
      actualCofiniteQuotientSource_cusps (cofiniteMarkedImage (s x)) (C x)⟩
    planarSide := fun {x} => p x
    planarGeometry := fun {x} c S h =>
      actual_cofinite_curve_planarSide_simple_stable l (s x) (C x) D c S h
    measurable_primitiveCount := measurable_actual_selected_cofinite_primitive_count l s C hs
    measurable_planarCount := measurable_actual_selected_cofinite_planar_count (g := g) l s C hs
    orderedCut := fun x κ hi hs hd =>
      ⟨actualMarkedOrderedCut (s x) (C x) κ hi hs hd D,fun hg i S =>
        actual_marked_ordered_cut_planarSide (s x) (C x) κ hi hs hd D hg l (hC x) i S⟩
    realizeCut := fun x κ hi hs hd E iso => by
      let Cx := C x
      let Γ := cofiniteMarkedImage (s x)
      let : DiscreteTopology Cx.lift.group := Cx.discrete
      let : IsCancelSMul Cx.lift.group ℍ := Cx.free
      exact nativeActualCutPieces Cx.lift.group (actual_reference_native_finite_area Γ Cx.lift)
        (peripheralCuspClassEquiv Γ.val Cx.lift Cx.peripheral) κ hi hs hd E iso
    regularity := fun x => actualCofiniteQuotientSource_regularity (cofiniteMarkedImage (s x)) (C x)
    cofinite := fun x => by
      let Γ := cofiniteMarkedImage (s x)
      change IsCofinite
        (sourceGroup (B x).surface (actualCofiniteQuotientSource_regularity Γ (C x)))
      rw [actualCofiniteQuotientSource_group Γ (C x)]
      exact Γ.property
    area := fun x =>
      actualCofiniteQuotientSource_areaCompatibility (cofiniteMarkedImage (s x)) (C x) _
    measurableGroup := measurable_actualCofiniteQuotientSource_group s hs C }

private def emptyFixedCurveData (X : Type) [MeasurableSpace X] [IsEmpty X]
    (g n : ℕ) : CofiniteWPCurveData X g n where
  model := isEmptyElim
  complete := isEmptyElim
  cusped := isEmptyElim
  topology := isEmptyElim
  planarSide := fun {x} => isEmptyElim x
  planarGeometry := fun {x} => isEmptyElim x
  measurable_primitiveCount := fun _ => by
    convert (measurable_const : Measurable (fun _ : X => (0 : ℕ))) using 1
  measurable_planarCount := fun _ _ => by
    convert (measurable_const : Measurable (fun _ : X => (0 : ℕ))) using 1
  orderedCut := fun x => isEmptyElim x
  realizeCut := fun x => isEmptyElim x
  regularity := isEmptyElim
  cofinite := isEmptyElim
  area := isEmptyElim
  measurableGroup := by
    intro A _
    have h : (fun x : X => (sourceGroup ((isEmptyElim x : BorderedGeometry.{0, 0})).surface
      (isEmptyElim x)).val) ⁻¹' A = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x => isEmptyElim x
    exact h.symm ▸ MeasurableSet.empty

/-- The ordinary complete WP probability geometry depends on the original orbifold sample
space and its marked hyperbolic surfaces. -/
def actualWPCofiniteCurveData (g n : ℕ) :
    CofiniteWPCurveData (actualWPModuli g n (fun _ => 0)) g n := by
  classical
  by_cases st : Stable g n
  · exact actualWPStableFixedCurveData g n st
  · let : IsEmpty (actualWPModuli g n (fun _ => 0)) :=
      actualWPModuli_isEmpty_of_not_stable g n (fun _ => 0) st
    exact emptyFixedCurveData _ g n

section Assemble

variable {Ψ : PsiTheory} (I : IntersectionRealization.{0} Ψ)
  (h : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) →
    let D := I.classes g n
    (actualWPModuliMeasure g n L univ).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
        (dimension g n).factorial)

local notation "G" => actualWeilPeterssonGeometryOfCohomologicalComparison I h

/-- The actual hyperbolic curves of the same original canonical WP measure. -/
def actualHyperbolicCurveGeometryOfCohomologicalComparison :
    HyperbolicCurveGeometry.{0, 0, 0} G where
  Primitive g n x := ((actualWPCofiniteCurveData g n).model x).curves.Primitive
  length := fun {g n X} => ((actualWPCofiniteCurveData g n).model X).curves.length
  length_pos := fun {g n X} c =>
    (((actualWPCofiniteCurveData g n).model X).curves.representative c).period_pos
  simple := fun {g n X} => projectedOriginalCurveSimple ((actualWPCofiniteCurveData g n).model X)
  planarSide := fun {g n X} => (actualWPCofiniteCurveData g n).planarSide (x := X)
  planar_simple := fun {g n _X} c S he => ((actualWPCofiniteCurveData g n).planarGeometry c S he).1
  planar_stable := fun {g n _X} c S he => ((actualWPCofiniteCurveData g n).planarGeometry c S he).2
  shortPrimitive := fun {g n} X => ((actualWPCofiniteCurveData g n).model X).curves.short
  mem_shortPrimitive := fun {g n} X => ((actualWPCofiniteCurveData g n).model X).curves.mem_short
  measurable_primitiveCount := fun g n => (actualWPCofiniteCurveData g n).measurable_primitiveCount
  measurable_planarCount := fun g n => (actualWPCofiniteCurveData g n).measurable_planarCount

local notation "H" => actualHyperbolicCurveGeometryOfCohomologicalComparison I h

/-- The original curves share literally their actual complete source
primitive type and length. -/
def actualWPAmbientRealizationOfCohomologicalComparison : AmbientRealization H where
  model g n := (actualWPCofiniteCurveData g n).model
  cusped g n := (actualWPCofiniteCurveData g n).cusped
  topology g n := (actualWPCofiniteCurveData g n).topology
  primitiveEquiv _ _ _ := Equiv.refl _
  length_eq _ _ _ _ := rfl

local notation "A" => actualWPAmbientRealizationOfCohomologicalComparison I h

/-- The same ambient model uses the entire actual covering plane. -/
theorem actual_wp_ambient_complete_of_cohomological_comparison : CompleteAmbient A :=
  fun g n => (actualWPCofiniteCurveData g n).complete

set_option maxHeartbeats 600000 in
-- The shared source fields reduce together through the literal cut-piece provider.
/-- The same quotient has the canonical original deck and area readouts,
with its own measurable represented group on the original WP space. -/
theorem actual_wp_source_bundle_of_cohomological_comparison :
    SourceBundle A (actual_wp_ambient_complete_of_cohomological_comparison I h) where
  regularity g n _ := (actualWPCofiniteCurveData g n).regularity
  geometry g n _ X := quotientGeometrySpecification
    (sourceGroup ((actualWPCofiniteCurveData g n).model X).surface
      ((actualWPCofiniteCurveData g n).regularity X))
  areaCompatibility g n _ := (actualWPCofiniteCurveData g n).area
  measurableGroup g n _ := (actualWPCofiniteCurveData g n).measurableGroup

set_option maxHeartbeats 1000000 in
-- The marked charts, cusp atlas and ambient group share the dependent WP source.
/-- The literal original WP source fields on the same canonical geometry,
with a positive oriented original cusp in every labelled reference slot. -/
def actualCanonicalWPTypeSource (g n : ℕ) (st : Stable g n)
    (hPositive : ∀ j, PositiveParabolicPSL ((actualWPPeripheral g n st).generator j : PSL2)) :
    ClassicalWPTypeSource (actual_wp_source_bundle_of_cohomological_comparison I h) g n st := by
  let R := actualWPReference g n st
  let P := actualWPPeripheral g n st
  let D := actualWPPants g n st
  let L : Fin n → ℝ := fun _ => 0
  let hL : ∀ i, 0 ≤ L i := fun _ => le_rfl
  let hSource := exists_actual_WP_stable_curve_source g n st
  let s := hSource.choose
  let C := hSource.choose_spec.choose
  let hs := hSource.choose_spec.choose_spec.2.1
  let hC := hSource.choose_spec.choose_spec.2.2
  let M := actualGeometricMarkingGroup P
  let F₀ := actualWPStableFN g n st L hL
  let F := cofiniteCoordinatesOfActualZeroSlice F₀
  let z := (actualZeroSliceIdentification P).moduli.toMeasurableEquiv
  let e₀ := actualWPStableModuliEquiv g n L st hL
  let d := e₀.trans z
  let e := d.symm
  let μ := actualWPModuliMeasure g n L
  let S := actual_wp_source_bundle_of_cohomological_comparison I h
  let model (x : actualWPModuli g n L) :=
    actualCofiniteQuotientSource (cofiniteMarkedImage (s x)) (C x)
  have hGroup (x : actualWPModuli g n L) : S.group g n st x = FN.markedImage (s x) := by
    have hModel : (A).model g n x = model x := by
      change (actualWPCofiniteCurveData g n).model x = model x
      unfold actualWPCofiniteCurveData
      rw [dite_eq_left st]
      rfl
    have hCongr {B₁ B₂ : BorderedGeometry.{0, 0}} (he : B₁ = B₂)
        (h₁ : DeckRegularity B₁.surface) (h₂ : DeckRegularity B₂.surface) :
        sourceGroup B₁.surface h₁ = sourceGroup B₂.surface h₂ := by
      cases he
      rfl
    exact (hCongr hModel (S.regularity g n st x)
      (actualCofiniteQuotientSource_regularity (cofiniteMarkedImage (s x)) (C x))).trans
      (actualCofiniteQuotientSource_group (cofiniteMarkedImage (s x)) (C x) _)
  let C' (x : actualWPModuli g n L) : LabelledCuspGeometry (S.group g n st x) n :=
    (hGroup x).symm ▸ C x
  let O₀ := (actualWPStableMeasure_orbifold g n st L hL).some
  have hCharts : Nonempty (OrbifoldMeasureCharts P F M
      (actualInversePrecompositionAction P M) e μ) := by
    apply actual_cofinite_orbifold_charts_of_zero_slice F₀ M e μ
    have hMap : (z.trans e).symm = e₀ := by
      ext x
      change z.symm (d x) = e₀ x
      exact z.symm_apply_apply (e₀ x)
    rw [hMap,map_actualWPStableModuliEquiv g n L st hL]
    exact O₀
  let ρ₀ := original_cofinite_reference_inclusion P
  have hPos (j : Fin n) : PositiveParabolicPSL (ρ₀.val.hom (P.generator j)) :=
    hPositive j
  refine ⟨R,P,D,F,M,actualInversePrecompositionAction P M,actualOrbitDictionary P,
    e,C',?_,Classical.choice hCharts⟩
  intro ρ
  let x := e (FN.toUnmarkedClass ρ)
  have hEq : FN.toUnmarkedClass ρ = FN.toUnmarkedClass (s x) := by
    exact (d.apply_symm_apply (FN.toUnmarkedClass ρ)).symm.trans (hs x).symm
  have hOrbit := (actualOrbitDictionary P _ _).mpr
    ((toUnmarkedClass_eq_iff_labelledImageEquivalent P _ _).mp hEq)
  have hPeriph : (C x).peripheral = markedImagePeripheral (s x) :=
    actual_signed_marked_cusp_peripheral_eq_of_positive (s x) (C x) (hC x) (fun j =>
      actual_positive_peripheral_orientation_on_marked_FN F ρ₀ j (hPos j) (s x))
  have hActual : IsSameLabelledSource P ρ (FN.markedImage (s x)) (C x).peripheral := by
    rw [hPeriph]
    exact sameLabelledSource_markedImage_of_markingOrbit hOrbit
  have hCongr {Γ : SurfaceGroup} (eq : Γ = FN.markedImage (s x)) :
      IsSameLabelledSource P ρ Γ ((eq.symm ▸ C x : LabelledCuspGeometry Γ n).peripheral) := by
    subst Γ
    exact hActual
  exact hCongr (hGroup x)

/-- The actual complete-cusped WP source dictionary for the original
probability family, using its same selected cofinite surfaces and charts. -/
def actualCanonicalWPSource
    (hPositive : ∀ g n (st : Stable g n) j,
      PositiveParabolicPSL ((actualWPPeripheral g n st).generator j : PSL2)) :
    ClassicalWPSource (actual_wp_source_bundle_of_cohomological_comparison I h) where
  typeData g n st := actualCanonicalWPTypeSource I h g n st (hPositive g n st)

/-- The positive ordered references of the canonical WP family supply
its complete original source dictionary. -/
def actualCanonicalPositiveWPSource :
    ClassicalWPSource (actual_wp_source_bundle_of_cohomological_comparison I h) :=
  actualCanonicalWPSource I h actualWPPeripheral_positive


section ActualMulticurves

open WP.Combinatorics.StableCutData WP.External.ShortFillingGeometry
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers

private def canonicalCurveDisjoint
    {g n : ℕ} {x : actualWPModuli g n (fun _ => 0)}
    (c d : (H).Primitive g n x) : Prop :=
  let B := (actualWPCofiniteCurveData g n).model x
  Disjoint (B.curves.trace c) (B.curves.trace d)

private def actualCanonicalOrderedCutWithPlanar {g n r : ℕ}
    (x : actualWPModuli g n (fun _ => 0)) (κ : Fin r → (H).Primitive g n x)
    (hi : Injective κ) (hs : ∀ i, (H).simple (κ i))
    (hd : ∀ i j, i ≠ j → canonicalCurveDisjoint I h (κ i) (κ j)) :
    {D : Raw g n r // 0 < g → ∀ i S, (H).planarSide (κ i) = some S ↔ D.val.PlanarSide i S} :=
  (actualWPCofiniteCurveData g n).orderedCut x κ hi hs hd

private def canonicalCutOrbitMem {g n r : ℕ} (o : RawClasses g n r)
    (x : actualWPModuli g n (fun _ => 0)) (κ : Fin r → (H).Primitive g n x) : Prop :=
  ∃ (hi : Injective κ) (hs : ∀ i, (H).simple (κ i))
    (hd : ∀ i j, i ≠ j → canonicalCurveDisjoint I h (κ i) (κ j)),
    Quotient.mk (rawSetoid g n r) (actualCanonicalOrderedCutWithPlanar I h x κ hi hs hd).val = o

/-- The actual labelled ordered cut classes of the canonical WP curve
families, with their original physical simple and disjoint representatives. -/
def actualCanonicalWPMulticurveTopology : MulticurveTopology.{0, 0, 0, 0} G H where
  disjoint := canonicalCurveDisjoint I h
  Orbit := RawClasses
  orbitFinite := fun _ _ _ => Fintype.ofFinite _
  orbitMem := canonicalCutOrbitMem I h
  orbit_injective := by
    rintro _ _ _ _ _ _ ⟨hi,_,_,_⟩
    exact hi
  orbit_simple := by
    rintro _ _ _ _ _ _ ⟨_,hs,_,_⟩
    exact hs
  orbit_disjoint := by
    rintro _ _ _ _ _ _ ⟨_,_,hd,_⟩
    exact hd
  orbit_partition := by
    intro g n r x κ hi hs hd
    let q := actualCanonicalOrderedCutWithPlanar I h x κ hi hs hd
    let o := Quotient.mk (rawSetoid g n r) q.val
    refine ⟨o,⟨hi,hs,hd,rfl⟩,?_⟩
    rintro o' ⟨hi',hs',hd',h'⟩
    exact h'.symm
  cut := fun o => o.out.val
  cut_stable := fun o => o.out.property.1
  cut_euler := fun o => o.out.property.2.2
  cut_connected := fun o => o.out.property.2.1
  planarSide_iff := by
    intro g n r o x κ hκ hg i S
    obtain ⟨hi,hs,hd,he⟩ := hκ
    let D := actualCanonicalOrderedCutWithPlanar I h x κ hi hs hd
    have hIso : Nonempty (D.val.val.Isomorphism o.out.val) :=
      (rawClass_eq_iff D.val o.out).mp (he.trans (Quotient.out_eq o).symm)
    obtain ⟨E⟩ := hIso
    exact (D.property hg i S).trans (E.planarSide i S)
  cut_classifies := by
    intro g n r o p hp
    exact ((Quotient.out_eq o).symm.trans ((rawClass_eq_iff o.out p.out).mpr hp)).trans
      (Quotient.out_eq p)
  cut_realizes := by
    intro g n r D hS hC hE
    let d : Raw g n r := ⟨D,hS,hC,hE⟩
    let o := Quotient.mk (rawSetoid g n r) d
    exact ⟨o,(rawClass_eq_iff d o.out).mp (Quotient.out_eq o).symm⟩

/-- The actual ordered cuts and canonical ambient curves share their
literal geometric notions of simplicity and disjointness. -/
theorem actual_canonical_WP_ambient_curve_compatibility :
    AmbientCurveCompatibility A (actualCanonicalWPMulticurveTopology I h) where
  complete_domain := actual_wp_ambient_complete_of_cohomological_comparison I h
  simple_iff := fun _ _ _ _ => Iff.rfl
  disjoint_iff := fun _ _ _ _ _ _ => Iff.rfl


private theorem canonicalCutRepresentativeIsomorphic {g n r : ℕ} (o : RawClasses g n r)
    (x : actualWPModuli g n (fun _ => 0)) (κ : Fin r → (H).Primitive g n x)
    (hi : Injective κ) (hs : ∀ i, (H).simple (κ i))
    (hd : ∀ i j, i ≠ j → canonicalCurveDisjoint I h (κ i) (κ j))
    (ho : canonicalCutOrbitMem I h o x κ) :
    Nonempty ((actualCanonicalOrderedCutWithPlanar I h x κ hi hs hd).val.val.Isomorphism
      o.out.val) := by
  obtain ⟨_,_,_,he⟩ := ho
  exact (rawClass_eq_iff _ o.out).mp (he.trans (Quotient.out_eq o).symm)

private def canonicalActualCutPieces {g n r : ℕ}
    (o : (actualCanonicalWPMulticurveTopology I h).Orbit g n r)
    (x : actualWPModuli g n (fun _ => 0)) (κ : Fin r → (H).Primitive g n x)
    (ho : (actualCanonicalWPMulticurveTopology I h).orbitMem o x κ) :
    ActualCutPieces ((actualWPCofiniteCurveData g n).model x) κ o.out.val := by
  let T := actualCanonicalWPMulticurveTopology I h
  let hi := T.orbit_injective o x κ ho
  let hs := T.orbit_simple o x κ ho
  let hd := T.orbit_disjoint o x κ ho
  let iso := (canonicalCutRepresentativeIsomorphic I h o x κ hi hs hd ho).some
  exact (actualWPCofiniteCurveData g n).realizeCut x κ hi hs hd o.out.val iso

/-- The literal component pieces over any actual ordered tuple retain the
ambient image and transport its exact cusp and side labels to the catalogue. -/
def actualCanonicalWPCutComponentRealization {g n r : ℕ}
    (o : (actualCanonicalWPMulticurveTopology I h).Orbit g n r)
    (x : actualWPModuli g n (fun _ => 0)) (κ : Fin r → (H).Primitive g n x)
    (ho : (actualCanonicalWPMulticurveTopology I h).orbitMem o x κ) :
    CutComponentRealization A (actualCanonicalWPMulticurveTopology I h) o x κ ho where
  piece := (canonicalActualCutPieces I h o x κ ho).piece
  componentEquiv := (canonicalActualCutPieces I h o x κ ho).componentEquiv
  image_eq := (canonicalActualCutPieces I h o x κ ho).image_eq
  genus_eq := (canonicalActualCutPieces I h o x κ ho).genus_eq
  cuspEquiv := (canonicalActualCutPieces I h o x κ ho).cuspEquiv
  halfSideEquiv := (canonicalActualCutPieces I h o x κ ho).halfSideEquiv
  boundary_eq := (canonicalActualCutPieces I h o x κ ho).boundary_eq

/-- The genuine regions belong to the same physical components as the cut. -/
theorem actual_canonical_WP_cut_component_region {g n r : ℕ}
    (o : (actualCanonicalWPMulticurveTopology I h).Orbit g n r)
    (x : actualWPModuli g n (fun _ => 0)) (κ : Fin r → (H).Primitive g n x)
    (ho : (actualCanonicalWPMulticurveTopology I h).orbitMem o x κ)
    (c : Fin ((actualCanonicalWPMulticurveTopology I h).cut o).components) :
    IntrinsicRegionData ((A).model g n x)
      ((actualCanonicalWPCutComponentRealization I h o x κ ho).piece c) :=
  (canonicalActualCutPieces I h o x κ ho).region c

/-- The component boundary is its original geodesic cut boundary. -/
theorem actual_canonical_WP_cut_component_boundary {g n r : ℕ}
    (o : (actualCanonicalWPMulticurveTopology I h).Orbit g n r)
    (x : actualWPModuli g n (fun _ => 0)) (κ : Fin r → (H).Primitive g n x)
    (ho : (actualCanonicalWPMulticurveTopology I h).orbitMem o x κ)
    (c : Fin ((actualCanonicalWPMulticurveTopology I h).cut o).components) :
    IntrinsicBoundaryData ((A).model g n x)
      ((actualCanonicalWPCutComponentRealization I h o x κ ho).piece c) :=
  (canonicalActualCutPieces I h o x κ ho).boundary c

end ActualMulticurves


section ActualMarkedLengthWindows

open WP.V5.Stage1.TrueCutRecording WP.V5.SourceCuspLabels
open WP.V5.Spectral.ActualCuspCountProof WP.Geometry.HyperbolicCusps
open WP.V5.Local.CoreEndsDictionary

local notation "S₀" => actual_wp_source_bundle_of_cohomological_comparison I h
local notation "W₀" => actualCanonicalPositiveWPSource I h
local notation "hc" => actual_wp_ambient_complete_of_cohomological_comparison I h
local notation "T₀" => actualCanonicalWPMulticurveTopology I h

/-- The chosen coherent lift reads the exact labelled cusps of the
canonical original WP source. -/
def actualCanonicalWPWindowCuspLabels (g n : ℕ) (st : Stable g n)
    (x : actualWPModuli g n (fun _ => 0)) :
    Fin n ≃ ParabolicCuspClass (chosenSourceLift ((A).model g n x).surface).group := by
  let B := (A).model g n x
  let k := chosenSourceLift B.surface
  let : DiscreteTopology k.group := source_lift_discrete B.surface k
  let : IsCancelSMul k.group ℍ := source_lift_free B.surface k
  exact peripheralCuspClassEquiv ((S₀).group g n st x) k
    (((W₀).typeData g n st).sourceCusps x).peripheral

/-- The actual window cusp labels are the original signed peripheral
classes in their chosen coherent lift. -/
theorem actual_canonical_WP_window_source_labels (g n : ℕ) (st : Stable g n) :
    SourceLabelsAgree A hc (actualCanonicalWPWindowCuspLabels I h g n st) W₀ st := by
  obtain ⟨b,hb⟩ := exists_actual_source_cusp_labels A hc W₀ g n st
  have hB : b = actualCanonicalWPWindowCuspLabels I h g n st := by
    funext x
    ext j
    exact original_sourceCusp_label_eq_peripheralCuspClass A hc W₀ st b hb x j
  exact hB ▸ hb

set_option maxHeartbeats 1000000 in
-- The source, its selected primitive model, both coherent lifts, and labels are dependent.
/-- The native descriptor defining the canonical ordered orbit is
isomorphic to the descriptor used by the original finite window. -/
private theorem actual_canonical_WP_window_descriptor_isomorphism {g n r : ℕ} {W : ℝ}
    (st : Stable g n) (x : actualWPModuli g n (fun _ => 0))
    (σ : Window ((A).model g n x) r W) :
    let κ := σ.val
    let D := actualCanonicalOrderedCutWithPlanar I h x κ σ.property.1
      σ.property.2.1 σ.property.2.2.1
    Nonempty (D.val.val.Isomorphism (descriptor ((A).model g n x) ((hc) g n x)
      (chosenSourceLift ((A).model g n x).surface)
      (actualCanonicalWPWindowCuspLabels I h g n st x) σ)) := by
  let hSource := exists_actual_WP_stable_curve_source g n st
  let s := hSource.choose
  let C := hSource.choose_spec.choose
  let Γ := cofiniteMarkedImage (s x)
  let F := actualWPCofiniteCurveData g n
  let Fs := actualWPStableFixedCurveData g n st
  let group (D : CofiniteWPCurveData (actualWPModuli g n (fun _ => 0)) g n) :=
    sourceGroup (D.model x).surface (D.regularity x)
  let C₀ : LabelledCuspGeometry (group F) n := ((W₀).typeData g n st).sourceCusps x
  let Cs : LabelledCuspGeometry (group Fs) n :=
    actualCofiniteQuotientSource_groupCusps Γ (C x) (Fs.regularity x)
  let readout (D : CofiniteWPCurveData (actualWPModuli g n (fun _ => 0)) g n)
      (Q : LabelledCuspGeometry (group D) n) : Prop := by
    let B := D.model x
    let k := chosenSourceLift B.surface
    let : DiscreteTopology k.group := source_lift_discrete B.surface k
    let : IsCancelSMul k.group ℍ := source_lift_free B.surface k
    let β := peripheralCuspClassEquiv (group D) k Q.peripheral
    exact ∀ τ : Window B r W,
      let E := (D.orderedCut x τ.val τ.property.1 τ.property.2.1 τ.property.2.2.1).val.val
      Nonempty (E.Isomorphism (descriptor B (D.complete x) k β τ))
  have e : F = Fs := by
    unfold F Fs actualWPCofiniteCurveData
    rw [dite_eq_left st]
  have hGroup : group Fs = Γ.val :=
    actualCofiniteQuotientSource_group Γ (C x) (Fs.regularity x)
  have hAtlas : C₀ = ((congrArg group e).trans hGroup).symm ▸ C x := by
    rfl
  have transportAtlas {U V Z : SurfaceGroup} (hUV : U = V) (hVZ : V = Z)
      (D : LabelledCuspGeometry Z n) :
      (hUV ▸ ((hUV.trans hVZ).symm ▸ D : LabelledCuspGeometry U n) : LabelledCuspGeometry V n) =
        hVZ.symm ▸ D := by
    cases hUV
    cases hVZ
    rfl
  have hC : ((congrArg group e) ▸ C₀ : LabelledCuspGeometry (group Fs) n) = Cs := by
    rw [hAtlas]
    exact transportAtlas (congrArg group e) hGroup (C x)
  have hReadout : readout Fs Cs :=
    fun τ => actual_cofinite_original_window_cut_isomorphism Γ (C x) τ
  have transfer {D E : CofiniteWPCurveData (actualWPModuli g n (fun _ => 0)) g n}
      (e' : D = E) (Q : LabelledCuspGeometry (group D) n) :
      readout D Q ↔ readout E ((congrArg group e') ▸ Q) := by
    cases e'
    rfl
  exact ((transfer e C₀).mpr (hC.symm ▸ hReadout)) σ

/-- The original geometric window detects exactly the canonical ordered
orbit of its physical primitive tuple. -/
theorem actual_canonical_WP_window_descriptor_iff_orbit {g n r : ℕ} {W : ℝ}
    (st : Stable g n) (o : (T₀).Orbit g n r)
    (x : actualWPModuli g n (fun _ => 0)) (σ : Window ((A).model g n x) r W) :
    Nonempty ((descriptor ((A).model g n x) ((hc) g n x)
      (chosenSourceLift ((A).model g n x).surface)
      (actualCanonicalWPWindowCuspLabels I h g n st x) σ).Isomorphism ((T₀).cut o)) ↔
      (T₀).orbitMem o x (((A).primitiveEquiv g n x).symm ∘ σ.val) := by
  let q := actualCanonicalOrderedCutWithPlanar I h x σ.val σ.property.1
    σ.property.2.1 σ.property.2.2.1
  have hIso := actual_canonical_WP_window_descriptor_isomorphism I h st x σ
  constructor
  · intro h
    obtain ⟨e⟩ := hIso
    obtain ⟨e'⟩ := h
    have hEq := (rawClass_eq_iff q.val o.out).mpr ⟨e.trans e'⟩
    exact ⟨σ.property.1,σ.property.2.1,σ.property.2.2.1,hEq.trans (Quotient.out_eq o)⟩
  · rintro ⟨hi,hs,hd,hOrbit⟩
    obtain ⟨e⟩ := hIso
    have hEq : Quotient.mk (rawSetoid g n r) q.val = Quotient.mk (rawSetoid g n r) o.out :=
      hOrbit.trans (Quotient.out_eq o).symm
    obtain ⟨e'⟩ := (rawClass_eq_iff q.val o.out).mp hEq
    exact ⟨e.symm.trans e'⟩

end ActualMarkedLengthWindows

end Assemble

end WP.V5.GenuineChildCut
