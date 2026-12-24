import Papers.WP.Proof.Local.GenuineCutModuli.CutFNDimensions
import Papers.WP.Proof.Local.WeilPetersson.FNCoordinates
import Mathlib.MeasureTheory.Constructions.Pi

/-! Factor the actual positive marked coordinate measure along an adapted
pants slot identification. Each component keeps its complete internal
Fenchel–Nielsen coordinates. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators

namespace WP.V5.GenuineChildCut

open WP.External WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Statements

variable {n r g : ℕ} (D : MulticurveCutData n r)

/-- The independent edge pairs and all original child pairs of the marked
positive chart. -/
abbrev CutFNPhysicalCoordinates := ((Fin r → ℝ) × (Fin r → ℝ)) ×
  (∀ c : Fin D.components, FNCoordinateSpace (D.genus c) (D.boundaryCount c))

/-- A retained internal pants slot in its original child component. -/
abbrev CutFNChildSlot := Σ c : Fin D.components,
  Fin (pantsDimension (D.genus c) (D.boundaryCount c))

/-- Reindex the literal length/twist coordinates of a parent chart adapted to
an ordered cut. The index derivation remains geometric at its caller. -/
def cutFNCoordinates (e : Fin (pantsDimension g n) ≃ Fin r ⊕ CutFNChildSlot D)
    (p : FNCoordinateSpace g n) : CutFNPhysicalCoordinates D :=
  ((fun i => p.1 (e.symm (.inl i)), fun i => p.2 (e.symm (.inl i))),
    fun c => (fun i => p.1 (e.symm (.inr ⟨c, i⟩)), fun i => p.2 (e.symm (.inr ⟨c, i⟩))))

private theorem volume_measurePreserving_pairCurry {I : Type*} [Fintype I]
    (V : I → Type*) [∀ i, Fintype (V i)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : I) (_ : V i) => ℝ × ℝ)) := by
  let q := MeasurableEquiv.piCurry (fun (i : I) (_ : V i) => ℝ × ℝ)
  apply MeasurePreserving.symm q.symm
  refine ⟨q.symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  have h : q.symm ⁻¹' (univ.pi s) = univ.pi (fun i => univ.pi fun j => s ⟨i, j⟩) := by
    ext x
    simp [Set.mem_pi, q]
    exact ⟨fun h i j => h ⟨i, j⟩, fun h ⟨i, j⟩ => h i j⟩
  rw [Measure.map_apply q.symm.measurable (MeasurableSet.univ_pi hs), h]
  change (Measure.pi (fun i => Measure.pi fun _ : V i => (volume : Measure (ℝ × ℝ))))
      (univ.pi fun i => univ.pi fun j => s ⟨i,j⟩) = _
  simp only [Measure.pi_pi, Fintype.prod_sigma]

theorem cutFNCoordinates_measurePreserving
    (e : Fin (pantsDimension g n) ≃ Fin r ⊕ CutFNChildSlot D) :
    MeasurePreserving (cutFNCoordinates D e) := by
  let I := Fin (pantsDimension g n)
  let V (c : Fin D.components) := Fin (pantsDimension (D.genus c) (D.boundaryCount c))
  have hPair := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ I).symm _
  have hIndex := volume_measurePreserving_piCongrLeft (fun _ : Fin r ⊕ CutFNChildSlot D => ℝ × ℝ) e
  have hSplit := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin r ⊕ CutFNChildSlot D => ℝ × ℝ)
  have hEdge := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin r)
  have hCurry := volume_measurePreserving_pairCurry V
  have hChildren := volume_preserving_pi (fun c : Fin D.components =>
    volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (V c))
  change MeasurePreserving (cutFNCoordinates D e) volume
    ((volume : Measure ((Fin r → ℝ) × (Fin r → ℝ))).prod
      (Measure.pi fun c => (volume : Measure (FNCoordinateSpace (D.genus c) (D.boundaryCount c)))))
  convert ((hEdge.prod (hChildren.comp hCurry)).comp (hSplit.comp (hIndex.comp hPair))) using 1
  funext p
  let q := MeasurableEquiv.piCongrLeft (fun _ : Fin r ⊕ CutFNChildSlot D => ℝ × ℝ) e
    ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ I).symm p)
  have hq (j : Fin r ⊕ CutFNChildSlot D) : q j = (p.1 (e.symm j), p.2 (e.symm j)) := by
    conv_lhs => rw [← e.apply_symm_apply j]
    exact MeasurableEquiv.piCongrLeft_apply_apply e _ (e.symm j)
  change cutFNCoordinates D e p =
    ((fun i => (q (.inl i)).1, fun i => (q (.inl i)).2),
      fun c => (fun i => (q (.inr ⟨c, i⟩)).1, fun i => (q (.inr ⟨c, i⟩)).2))
  simp only [cutFNCoordinates, hq]

private def cutFNPositiveFace : Set (CutFNPhysicalCoordinates D) :=
  (({x : Fin r → ℝ | ∀ i, 0 < x i} : Set (Fin r → ℝ)) ×ˢ univ) ×ˢ
    univ.pi (fun c => fnPositiveCone (D.genus c) (D.boundaryCount c))

private theorem cutFNPositiveFace_measurable : MeasurableSet (cutFNPositiveFace D) := by
  have hx : MeasurableSet {x : Fin r → ℝ | ∀ i, 0 < x i} := by
    rw [show {x : Fin r → ℝ | ∀ i, 0 < x i} = ⋂ i : Fin r, {x | 0 < x i} by ext x; simp]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  exact (hx.prod MeasurableSet.univ).prod
    (MeasurableSet.univ_pi fun c => (fnPositiveCone_open (D.genus c) (D.boundaryCount c)).measurableSet)

private theorem preimage_cutFNPositiveFace
    (e : Fin (pantsDimension g n) ≃ Fin r ⊕ CutFNChildSlot D) :
    cutFNCoordinates D e ⁻¹' cutFNPositiveFace D = fnPositiveCone g n := by
  ext p
  simp only [mem_preimage, cutFNCoordinates, cutFNPositiveFace, mem_prod, mem_univ, and_true,
    mem_ofPred_eq, mem_univ_pi, fnPositiveCone]
  constructor
  · rintro ⟨hB, hC⟩ i
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    rcases j with j | ⟨c, j⟩
    · exact hB j
    · exact hC c j
  · intro h
    exact ⟨fun i => h _, fun c j => h _⟩

/-- The exact positive parent coordinate volume in the actual edge/child
slot order. Edge twists keep their entire Lebesgue factor before quotienting
by their physical periods. -/
theorem map_positiveCoordinateMeasure_cutFNCoordinates
    (e : Fin (pantsDimension g n) ≃ Fin r ⊕ CutFNChildSlot D) :
    (positiveCoordinateMeasure g n).map (fun p : PositiveFNDomain g n => cutFNCoordinates D e p.val) =
      (((volume : Measure (Fin r → ℝ)).restrict {x | ∀ i, 0 < x i}).prod volume).prod
        (Measure.pi (fun c => fnCoordinateMeasure (D.genus c) (D.boundaryCount c))) := by
  have hF := cutFNCoordinates_measurePreserving D e
  change (positiveCoordinateMeasure g n).map (cutFNCoordinates D e ∘ Subtype.val) = _
  rw [← Measure.map_map hF.measurable measurable_subtype_coe, positiveCoordinateMeasure_map,
    ← preimage_cutFNPositiveFace D e, ← Measure.restrict_map hF.measurable (cutFNPositiveFace_measurable D), hF.map_eq]
  rw [cutFNPositiveFace]
  change ((volume : Measure ((Fin r → ℝ) × (Fin r → ℝ))).prod
    (Measure.pi (fun c => (volume : Measure (FNCoordinateSpace (D.genus c) (D.boundaryCount c)))))).restrict _ = _
  rw [← Measure.prod_restrict, Measure.restrict_pi_pi]
  have hE := (Measure.restrict_prod_eq_prod_univ (μ := (volume : Measure (Fin r → ℝ)))
    (ν := (volume : Measure (Fin r → ℝ))) {x : Fin r → ℝ | ∀ i, 0 < x i}).symm
  rw [show (volume : Measure ((Fin r → ℝ) × (Fin r → ℝ))).restrict
    ({x : Fin r → ℝ | ∀ i, 0 < x i} ×ˢ univ) =
      ((volume : Measure (Fin r → ℝ)).restrict {x | ∀ i, 0 < x i}).prod volume from hE]
  rfl

/-- The same factorization for the actual marked FN measure of the supplied
adapted reference chart. -/
theorem map_markedFNMeasure_cutFNCoordinates
    {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    {E : ReferencePants R P g} (F : ClassicalFNCoordinates E)
    (e : Fin (pantsDimension g n) ≃ Fin r ⊕ CutFNChildSlot D) :
    (markedFNMeasure F).map (fun p : MarkedClass P => cutFNCoordinates D e (F.chart p).val) =
      (((volume : Measure (Fin r → ℝ)).restrict {x | ∀ i, 0 < x i}).prod volume).prod
        (Measure.pi (fun c => fnCoordinateMeasure (D.genus c) (D.boundaryCount c))) := by
  have hf : Measurable (fun p : MarkedClass P => cutFNCoordinates D e (F.chart p).val) :=
    (cutFNCoordinates_measurePreserving D e).measurable.comp (measurable_subtype_coe.comp F.chart.measurable)
  rw [markedFNMeasure, Measure.map_map hf F.chart.symm.measurable]
  have he : (fun p : MarkedClass P => cutFNCoordinates D e (F.chart p).val) ∘ F.chart.symm =
      (fun p : PositiveFNDomain g n => cutFNCoordinates D e p.val) := by
    funext p
    change cutFNCoordinates D e (F.chart (F.chart.symm p)).val = cutFNCoordinates D e p.val
    rw [F.chart.apply_symm_apply]
  rw [he, map_positiveCoordinateMeasure_cutFNCoordinates D e]

end WP.V5.GenuineChildCut
