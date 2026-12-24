import Papers.WP.Proof.AlgebraicGeometry.ActualClutchOrderedSections
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchPrestable

/-! The full prestable family from a closed attachment and its field fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch

variable {S Z : Scheme.{0}} {g d m l : ℕ}
    (A : PointedPrestableFamily S g (m + 1)) (B : PointedPrestableFamily S d (l + 1))
    (r : Z ⟶ S) (i : A.curve ⟶ Z) (j : B.curve ⟶ Z)

variable {K : Type} [Field K]
local notation "k" => Spec (CommRingCat.of K)

/-- The two closed components of a fibre meet schematically at the specified marks. -/
def FibreAttachment (y : k ⟶ S) : Prop :=
  ∃ (u : pullback A.projection y ⟶ pullback r y)
    (v : pullback B.projection y ⟶ pullback r y),
    IsClosedImmersion u ∧ IsClosedImmersion v ∧
    u ≫ pullback.snd r y = pullback.snd A.projection y ∧
    v ≫ pullback.snd r y = pullback.snd B.projection y ∧
    IsPullback (fibreMarks A y (Fin.last m)) (fibreMarks B y (Fin.last l)) u v ∧
    Set.range u ∪ Set.range v = Set.univ

theorem family_fibre [IsProper r] (y : k ⟶ S) [IsReduced (pullback r y)]
    (h : FibreAttachment A B r y) : PrestableFieldFibre (pullback.snd r y) (g + d) := by
  obtain ⟨u, v, hu, hv, hu', hv', h₀, h₁⟩ := h
  let P := cartesianPrestableFamily A y
  let Q := cartesianPrestableFamily B y
  exact fibre _ _ _ _ _ (P.section_eq (Fin.last m)) (Q.section_eq (Fin.last l))
    (P.smoothMarks _) (Q.smoothMarks _) u v hu' hv' h₀ h₁
    (A.geometricFibres K y) (B.geometricFibres K y)

theorem family_connected
    (h : ∀ (L : Type) [Field L] (y : Spec (CommRingCat.of L) ⟶ S), FibreAttachment A B r y) :
    GeometricallyConnected r := by
  constructor
  intro L _ y U f p e
  obtain ⟨u, v, _, _, _, _, h₀, h₁⟩ := h L y
  have h₂ : ConnectedSpace ↥(pullback r y) := connected _ _ _ _ u v h₀ h₁
    (A.geometricFibres L y) (B.geometricFibres L y)
  exact e.isoPullback.hom.homeomorph.connectedSpace_iff.mpr h₂

theorem family_reduced
    (h : ∀ (L : Type) [Field L] (y : Spec (CommRingCat.of L) ⟶ S), IsReduced (pullback r y)) :
    GeometricallyReduced r :=
  ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr h⟩

/-- Ordered clutching over any base, retaining the actual curve, projection and sections. -/
def family [IsReduced Z] [IsProper r] [Flat r] [LocallyOfFinitePresentation r]
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ r = A.projection) (hj : j ≫ r = B.projection)
    (h : IsPullback (A.marks (Fin.last m)) (B.marks (Fin.last l)) i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (hred : ∀ (L : Type) [Field L] (y : Spec (CommRingCat.of L) ⟶ S), IsReduced (pullback r y))
    (hf : ∀ (L : Type) [Field L] (y : Spec (CommRingCat.of L) ⟶ S), FibreAttachment A B r y) :
    PointedPrestableFamily S (g + d) (m + l) where
  curve := Z
  projection := r
  proper := inferInstance
  flat := inferInstance
  lfp := inferInstance
  connected := family_connected A B r hf
  reduced := family_reduced r hred
  geometricFibres L _ y := by
    let : IsReduced (pullback r y) := hred L y
    exact family_fibre A B r y (hf L y)
  marks := marks A B i j
  section_eq := marks_section A B r i j hi hj
  disjoint := marks_disjoint A B i j h
  smoothMarks := marks_smooth A B r i j hi hj h hc

end WP.AlgebraicGeometry.MarkedCurves.Clutch
