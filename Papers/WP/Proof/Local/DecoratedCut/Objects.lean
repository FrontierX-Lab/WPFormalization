import Papers.WP.Proof.Local.BorderedSource.NativeFamily
import Papers.WP.Proof.External.ShortActualCutRealizationGeometry
import Mathlib.MeasureTheory.Constructions.Pi

/-! Definitions only. No instance of the proposed classical cut source is
asserted, and no external theorem or admission is introduced. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.DecoratedCutCandidate
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W0 : ClassicalWPSource B) (S : ClassicalBorderedSlices W0)
  {T : MulticurveTopology.{u,v,w,z} G H}
  {g n r : ℕ} (o : T.Orbit g n r)

abbrev PositiveLengths (r : ℕ) := {x : Fin r → ℝ // ∀ i, 0 < x i}

/-- Literal fixed-length product of the SAME G moduli, not a replacement law. -/
abbrev PieceTuple (x : Fin r → ℝ) :=
  ∀ c : Fin (T.cut o).components,
    G.Moduli ((T.cut o).genus c) ((T.cut o).boundaryCount c)
      ((T.cut o).boundaryLengths x c)

/-- Literal finite product of UNNORMALIZED full-orbifold WP measures. -/
def pieceWP (x : Fin r → ℝ) : Measure (PieceTuple o x) :=
  Measure.pi fun c => G.wpMeasure ((T.cut o).genus c) ((T.cut o).boundaryCount c)
    ((T.cut o).boundaryLengths x c)

/-- A genuine varying-length dependent family. Its measurable structure below
comes from actual total holonomy quotients, not an uncountable disjoint sum. -/
def CutModuli (_source : ClassicalBorderedSlices W0) := Σ x : PositiveLengths r, PieceTuple o x.val

def zeroSlots (c : Fin (T.cut o).components) : Set (Fin ((T.cut o).boundaryCount c)) :=
  {i | ∃ j, (Fintype.equivFin ((T.cut o).Boundary c)).symm i = Sum.inl j}

def cutLengthFace (x : PositiveLengths r) (c : Fin (T.cut o).components) :
    LengthFace ((T.cut o).boundaryCount c) (zeroSlots o c) := by
  classical
  refine ⟨(T.cut o).boundaryLengths x.val c, ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := (Fintype.equivFin ((T.cut o).Boundary c)).surjective i
  cases j with
  | inl j =>
    simp only [MulticurveCutData.boundaryLengths, Equiv.symm_apply_apply]
    exact ⟨fun _ => True.intro, fun h => False.elim (h ⟨j, by simp⟩)⟩
  | inr e =>
    simp only [MulticurveCutData.boundaryLengths, Equiv.symm_apply_apply]
    refine ⟨?_, fun _ => x.property e.val.1⟩
    rintro ⟨j, hj⟩
    simp at hj

abbrev PieceTotal (c : Fin (T.cut o).components) :=
  TotalModuli (W0.typeData ((T.cut o).genus c) ((T.cut o).boundaryCount c)
    (T.cut_stable o c)).referencePeripheral (zeroSlots o c)

/-- The actual source9 inclusion, via its full same-G equivalence at each slice. -/
def cutModuliToTotal (t : CutModuli (W0 := W0) (o := o) S) :
    (Fin r → ℝ) × (∀ c, PieceTotal W0 o c) :=
  (t.1.val, fun c => moduliSlice
    (W0.typeData ((T.cut o).genus c) ((T.cut o).boundaryCount c)
      (T.cut_stable o c)).referencePeripheral (cutLengthFace o t.1 c)
    (((S.typeSource _ _ (T.cut_stable o c)).toOriginal _
      (cutLengthFace o t.1 c).nonnegative).symm (t.2 c)))

/-- Induced by the genuine source9 total holonomy quotient, with its existing
quotient Borel structure. This is not induced by a proposed cut decoder. -/
instance : MeasurableSpace (CutModuli (W0 := W0) (o := o) S) :=
  MeasurableSpace.comap (cutModuliToTotal (W0 := W0) (S := S) (o := o)) inferInstance

/-- Actual input pairs, with no invented measurable structure on this dependent
primitive-curve family. Observable orbit sums are the measurable objects below. -/
def ActualOrbitPoint :=
  Σ X : G.Moduli g n (fun _ => 0),
    {κ : Fin r → H.Primitive g n X // T.orbitMem o X κ}

end WP.V5.DecoratedCutCandidate
