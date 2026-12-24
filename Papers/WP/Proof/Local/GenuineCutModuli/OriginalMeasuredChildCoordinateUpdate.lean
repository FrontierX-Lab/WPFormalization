import Papers.WP.Proof.Local.GenuineCutModuli.ActualMarkedChildCoordinateReadout
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MeasurablePhysicalCuffMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberRestriction
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalChamberSpectatorLengths

/-! A physical twist identity on exact restricted representatives
updates the same original marked child coordinates at the same length. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W)
  {g n k : ℕ} (D : MulticurveCutData n k) (stable : ∀ c, Stable (D.genus c) (D.boundaryCount c))
  (c : Fin D.components)
  {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n} (E : ReferencePants R P g)
  (C : MeasurablePhysicalFNCoordinates E (fun _ => 0)) (Z : BorderedWP.ZeroSliceIdentification P)
  (kept : Fin k → Fin (pantsDimension g n))
  (U : MarkedClass P → MarkedParameters W D stable)

local notation "S" => W.typeData (D.genus c) (D.boundaryCount c) (stable c)
local notation "Q" => (S).referencePeripheral
local notation "F" => (Slices.typeSource _ _ (stable c)).family
local notation "Pnt" ρ:max => Z.marked (BorderedWP.toMarkedClass ρ)
local notation "read" p:max => actualMarkedChildCoordinates W Slices D stable p c
local notation "L" x:max => D.boundaryLengths (x : PositiveLengths k).val c
local notation "χ" x:max => (F).coordinates (L x) (cutLengthFace D x c).nonnegative
local notation "X" => PositiveFNDomain g n
local notation "Y" => PositiveFNDomain (D.genus c) (D.boundaryCount c)
local notation "once" p:max => U (Z.marked (C.chart.symm p))

/-- The two measured charts read the same length for the inherited
cuff from the original ambient and its literal restricted holonomy. -/
theorem original_measured_child_coordinates_internal_length
    (J : Deck (S).reference.val →* Deck R.val)
    (hRep : ∀ ρ : BorderedWP.MarkedRepresentation P (fun _ => 0),
      ∃ v : BorderedWP.MarkedRepresentation Q (L (U (Pnt ρ)).1),
        v.val = restrictMarkedHolonomy J ρ.val ∧ BorderedWP.toMarkedClass v = (U (Pnt ρ)).2 c)
    (i : Fin (pantsDimension g n)) (j : Fin (pantsDimension (D.genus c) (D.boundaryCount c)))
    (hWord : pslConjugateOrInverse (E.axis i).deck (J ((S).pants.axis j).deck)) :
    ∀ p : X, (read (once p)).val.1 j = p.val.1 i := by
  intro p
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep (C.chart.symm p)
  have hp : BorderedWP.toMarkedClass ρ = C.chart.symm p := hρ
  obtain ⟨v,hv,hMark⟩ := hRep ρ
  rw [←hp]
  change ((χ (U (Pnt ρ)).1).chart ((U (Pnt ρ)).2 c)).val.1 j = p.val.1 i
  rw [←hMark,(χ (U (Pnt ρ)).1).actualLength]
  have hC := C.actualLength ρ i
  rw [hp,C.chart.apply_symm_apply] at hC
  rw [hv,hC]
  exact markedPhysicalLength_eq_of_signed_conjugate ρ.val hWord

/-- Use the actual geometric update of the original restricted marked
representatives to update the measured child readout. -/
theorem original_measured_child_coordinates_update
    (J : Deck (S).reference.val →* Deck R.val)
    (hLength : ∀ p : X, ∀ j, (once p).1.val j = p.val.1 (kept j))
    (hRep : ∀ ρ : BorderedWP.MarkedRepresentation P (fun _ => 0),
      ∃ v : BorderedWP.MarkedRepresentation Q (L (U (Pnt ρ)).1),
        v.val = restrictMarkedHolonomy J ρ.val ∧ BorderedWP.toMarkedClass v = (U (Pnt ρ)).2 c)
    (i : Fin (pantsDimension g n)) (update : ℝ → Y → Y)
    (hUpdate : ∀ (x : PositiveLengths k) (ρ τ : BorderedWP.MarkedRepresentation P (fun _ => 0))
      (u v : BorderedWP.MarkedRepresentation Q (L x)),
      u.val = restrictMarkedHolonomy J ρ.val → v.val = restrictMarkedHolonomy J τ.val →
      ∀ t, BorderedWP.PhysicalTwistRelation E i ρ τ t →
      ((χ x).chart (BorderedWP.toMarkedClass v)) = update t ((χ x).chart (BorderedWP.toMarkedClass u))) :
    ∀ (p : X) (t : ℝ), read (once (borderedFNTwistCoordinate i p t)) = update t (read (once p)) := by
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
  have hSame : (once p).1 = (once (borderedFNTwistCoordinate i p t)).1 := by
    apply Subtype.ext
    funext j
    exact (hLength p j).trans (hLength (borderedFNTwistCoordinate i p t) j).symm
  have hChanged : (U (Pnt ρ)).1 = (U (Pnt τ)).1 := by
    rw [hp,←hAt]
    exact hSame
  obtain ⟨u,hu,hU⟩ := hRep ρ
  obtain ⟨v,hv,hV⟩ := hRep τ
  have hRead (p₀ p₁ : MarkedParameters W D stable) (hL : p₀.1 = p₁.1)
      (u : BorderedWP.MarkedRepresentation Q (L p₀.1))
      (v : BorderedWP.MarkedRepresentation Q (L p₁.1))
      (hu : u.val = restrictMarkedHolonomy J ρ.val) (hv : v.val = restrictMarkedHolonomy J τ.val)
      (hU : BorderedWP.toMarkedClass u = p₀.2 c) (hV : BorderedWP.toMarkedClass v = p₁.2 c) :
      read p₁ = update t (read p₀) := by
    obtain ⟨x,w⟩ := p₀
    obtain ⟨y,z⟩ := p₁
    change x = y at hL
    subst y
    have h := hUpdate x ρ τ u v hu hv t hτ
    rw [hU,hV] at h
    exact h
  rw [hAt,←hp]
  exact hRead _ _ hChanged u v hu hv hU hV

end WP.V5.GenuineChildCut
