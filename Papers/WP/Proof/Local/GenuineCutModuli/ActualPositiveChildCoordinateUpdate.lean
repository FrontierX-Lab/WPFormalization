import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositiveChildReadout
import Papers.WP.Proof.Local.GenuineCutModuli.ActualMarkedChildCoordinateReadout
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MeasurablePhysicalCuffMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberRestriction
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalChamberSpectatorLengths

/-! A physical twist identity on exact restricted representatives
updates the same original marked child coordinates at the same length. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W)
  {g n k : ℕ} (D : MulticurveCutData n k) (stable : ∀ c, Stable (D.genus c) (D.boundaryCount c))
  (c : Fin D.components)
  {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n} (E : ReferencePants R P g)
  {L : Fin n → ℝ} (C : MeasurablePhysicalFNCoordinates E L)
  (U : BorderedWP.MarkedClass P L → CutFNPositiveChildren D)
  (x : BorderedWP.MarkedRepresentation P L → Fin k → ℝ)

local notation "S" => W.typeData (D.genus c) (D.boundaryCount c) (stable c)
local notation "Q" => (S).referencePeripheral
local notation "F" => (Slices.typeSource _ _ (stable c)).family
local notation "X" => PositiveFNDomain g n
local notation "Y" => PositiveFNDomain (D.genus c) (D.boundaryCount c)
local notation "T" => BorderedWP.MarkedRepresentation P L
local notation "A₀" ρ:max => inheritedCutLengths D c L (x ρ)
local notation "read" p:max => U (C.chart.symm p) c
local notation "point" ρ:max => BorderedWP.toMarkedClass ρ
local notation "χ" h:max => ((F).coordinates _ h).chart
local notation "rep" J:max =>
  ∀ ρ : T, ∃ (h : ∀ j, 0 ≤ (A₀ ρ) j) (u : BorderedWP.MarkedRepresentation Q (A₀ ρ)),
    u.val = restrictMarkedHolonomy J ρ.val ∧ (χ h) (point u) = U (point ρ) c

theorem positive_child_coordinates_internal_length
    (J : Deck (S).reference.val →* Deck R.val) (hRep : rep J)
    (i : Fin (pantsDimension g n)) (j : Fin (pantsDimension (D.genus c) (D.boundaryCount c)))
    (hWord : pslConjugateOrInverse (E.axis i).deck (J ((S).pants.axis j).deck)) :
    ∀ p : X, (read p).val.1 j = p.val.1 i := by
  intro p
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep (C.chart.symm p)
  have hp : point ρ = C.chart.symm p := hρ
  obtain ⟨h,v,hv,hMark⟩ := hRep ρ
  rw [←hp,←hMark,((F).coordinates _ h).actualLength]
  have hC := C.actualLength ρ i
  rw [hp,C.chart.apply_symm_apply] at hC
  rw [hv,hC]
  exact markedPhysicalLength_eq_of_signed_conjugate ρ.val hWord

theorem positive_child_coordinates_update
    (J : Deck (S).reference.val →* Deck R.val) (hRep : rep J)
    (kept : Fin k → Fin (pantsDimension g n))
    (hLength : ∀ (ρ : T) j, x ρ j = (C.chart (point ρ)).val.1 (kept j))
    (i : Fin (pantsDimension g n)) (update : ℝ → Y → Y)
    (hUpdate : ∀ (B : Fin (D.boundaryCount c) → ℝ) (hB : ∀ j, 0 ≤ B j)
      (ρ τ : T) (u v : BorderedWP.MarkedRepresentation Q B),
      u.val = restrictMarkedHolonomy J ρ.val → v.val = restrictMarkedHolonomy J τ.val →
      ∀ t, BorderedWP.PhysicalTwistRelation E i ρ τ t →
      (χ hB) (point v) = update t ((χ hB) (point u))) :
    ∀ (p : X) (t : ℝ), read (borderedFNTwistCoordinate i p t) = update t (read p) := by
  intro p t
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep (C.chart.symm p)
  have hp : BorderedWP.toMarkedClass ρ = C.chart.symm p := hρ
  obtain ⟨τ,hτ⟩ := C.physicalTwists ρ i t
  have hρC : C.chart (BorderedWP.toMarkedClass ρ) = p :=
    (congrArg C.chart hp).trans (C.chart.apply_symm_apply p)
  have hτC : C.chart (BorderedWP.toMarkedClass τ) = borderedFNTwistCoordinate i p t := by
    rw [C.actualTwist ρ τ i t hτ,hρC]
  have hAt : C.chart.symm (borderedFNTwistCoordinate i p t) = BorderedWP.toMarkedClass τ :=
    (C.chart.symm_apply_eq).mpr hτC.symm
  have hx : x ρ = x τ := by
    funext k
    rw [hLength,hLength,hρC,hτC]
    rfl
  have hEq : A₀ ρ = A₀ τ := by rw [hx]
  obtain ⟨h,u,hu,hU⟩ := hRep ρ
  obtain ⟨g',v,hv,hV⟩ := hRep τ
  have align (a b : Fin (D.boundaryCount c) → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
      (he : a = b) (u : BorderedWP.MarkedRepresentation Q a)
      (v : BorderedWP.MarkedRepresentation Q b)
      (hu : u.val = restrictMarkedHolonomy J ρ.val) (hv : v.val = restrictMarkedHolonomy J τ.val) :
      (χ hb) (point v) = update t ((χ ha) (point u)) := by
    subst b
    exact hUpdate a ha ρ τ u v hu hv t hτ
  rw [hAt,←hp,←hU,←hV]
  exact align _ _ h g' hEq u v hu hv

end WP.V5.GenuineChildCut
