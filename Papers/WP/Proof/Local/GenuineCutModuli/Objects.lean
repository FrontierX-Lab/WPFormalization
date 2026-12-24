import Papers.WP.Proof.Local.DecoratedCut.Objects

/-! Actual physical child-moduli and marked parameter spaces for an explicit
cut descriptor, independent of arbitrary weak T.cut tags. Definitions only:
no common source, selector, gluing map or disintegration is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.GenuineChildCut
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W0 : ClassicalWPSource B) (S : ClassicalBorderedSlices W0)
  {n r : ℕ} (D : MulticurveCutData n r)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

abbrev PositiveLengths := WP.V5.DecoratedCutCandidate.PositiveLengths

abbrev PieceTuple (x : Fin r → ℝ) :=
  ∀ c : Fin D.components, G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c)

def pieceWP (x : Fin r → ℝ) : Measure (PieceTuple (G := G) D x) :=
  Measure.pi fun c => G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c)

abbrev pieceReference (c : Fin D.components) :=
  (W0.typeData (D.genus c) (D.boundaryCount c) (st c)).referencePeripheral

abbrev PieceRepresentation (x : Fin r → ℝ) (c : Fin D.components) :=
  BorderedWP.MarkedRepresentation (pieceReference W0 D st c) (D.boundaryLengths x c)

def zeroSlots (c : Fin D.components) : Set (Fin (D.boundaryCount c)) :=
  {i | ∃ j, (Fintype.equivFin (D.Boundary c)).symm i = Sum.inl j}

def cutLengthFace (x : PositiveLengths r) (c : Fin D.components) :
    LengthFace (D.boundaryCount c) (zeroSlots D c) := by
  classical
  refine ⟨D.boundaryLengths x.val c, ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := (Fintype.equivFin (D.Boundary c)).surjective i
  cases j with
  | inl j =>
    simp only [MulticurveCutData.boundaryLengths, Equiv.symm_apply_apply]
    exact ⟨fun _ => True.intro, fun h => False.elim (h ⟨j, by simp⟩)⟩
  | inr e =>
    simp only [MulticurveCutData.boundaryLengths, Equiv.symm_apply_apply]
    refine ⟨?_, fun _ => x.property e.val.1⟩
    rintro ⟨j, hj⟩
    simp at hj

/-- Literal physical edge lengths and the entire same-G component moduli tuple. -/
def CutModuli (_S : ClassicalBorderedSlices W0)
    (_st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c)) :=
  Σ x : PositiveLengths r, PieceTuple (G := G) D x.val

abbrev PieceTotal (c : Fin D.components) :=
  TotalModuli (pieceReference W0 D st c) (zeroSlots D c)

/-- The measurable structure is fixed by actual joint holonomy quotients,
independently of every future actual-cut decoder. -/
def cutModuliToTotal (t : CutModuli (W0 := W0) (D := D) S st) :
    (Fin r → ℝ) × (∀ c, PieceTotal W0 D st c) :=
  (t.1.val, fun c => moduliSlice (pieceReference W0 D st c) (cutLengthFace D t.1 c)
    (((S.typeSource _ _ (st c)).toOriginal _
      (cutLengthFace D t.1 c).nonnegative).symm (t.2 c)))

instance cutModuliMeasurable : MeasurableSpace (CutModuli (W0 := W0) (D := D) S st) :=
  MeasurableSpace.comap (cutModuliToTotal W0 S D st) inferInstance

/-- Marked cut parameters on the same physical length face. Their joint sigma
algebra comes from actual marked holonomy quotients, not from a cut selector. -/
def MarkedParameters := Σ x : PositiveLengths r,
  ∀ c, BorderedWP.MarkedClass (pieceReference W0 D st c) (D.boundaryLengths x.val c)

abbrev PieceMarkedTotal (c : Fin D.components) :=
  TotalMarkedClass (pieceReference W0 D st c) (zeroSlots D c)

def markedParametersToTotal (t : MarkedParameters W0 D st) :
    (Fin r → ℝ) × (∀ c, PieceMarkedTotal W0 D st c) :=
  (t.1.val, fun c => markedSlice (pieceReference W0 D st c) (cutLengthFace D t.1 c) (t.2 c))

instance markedParametersMeasurable : MeasurableSpace (MarkedParameters W0 D st) :=
  MeasurableSpace.comap (markedParametersToTotal W0 D st) inferInstance

/-- The actual physical twist boxes over marked component parameters.
No gluing map is supplied, and the observable target below is twist independent. -/
def TwistedMarkedParameters := Σ t : MarkedParameters W0 D st,
  {τ : Fin r → ℝ // ∀ e, 0 ≤ τ e ∧ τ e < t.1.val e}

def twistedMarkedParametersToProduct (p : TwistedMarkedParameters W0 D st) :
    MarkedParameters W0 D st × (Fin r → ℝ) := (p.1, p.2.val)

instance twistedMarkedParametersMeasurable :
    MeasurableSpace (TwistedMarkedParameters W0 D st) :=
  MeasurableSpace.comap (twistedMarkedParametersToProduct W0 D st) inferInstance

/-- Independent physical edge variables, with ordinary product Lebesgue measure.
Equal lengths on two incident sides are substituted, never diagonal-restricted. -/
def positiveLengthMeasure : Measure (PositiveLengths r) :=
  (volume : Measure (Fin r → ℝ)).comap Subtype.val

end WP.V5.GenuineChildCut
