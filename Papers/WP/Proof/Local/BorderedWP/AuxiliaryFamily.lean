import Papers.WP.Proof.Local.BorderedWP.QuotientAction
import Papers.WP.Proof.Local.WeilPetersson.ClassicalWPSource

/-! An uninhabited independently classical AUXILIARY bordered WP source.
No identification with arbitrary old positive-L G measures is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.Local.BorderedWP
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint WP.External
open WP.External.HyperbolicPacking

/-- Exact identity of the zero slice on the SAME raw holonomy homomorphisms.
No arbitrary zero-surface decoder or relabelling is accepted. Existence is a
normal complete-finite-area Fuchsian/marked-quotient theorem, left unconstructed. -/
structure ZeroSliceIdentification {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) where
  admissible_iff : ∀ rho : Representation R, MixedAdmissible P (fun _ => 0) rho ↔ Admissible P rho
  marked : MarkedClass P (fun _ => 0) ≃ₜ FN.MarkedClass P
  marked_rep : ∀ rho : MarkedRepresentation P (fun _ => 0),
    marked (toMarkedClass rho) = FN.toMarkedClass ⟨rho.val,(admissible_iff rho.val).mp rho.property⟩
  moduli : Moduli P (fun _ => 0) ≃ₜ UnmarkedClass P
  moduli_rep : ∀ rho : MarkedRepresentation P (fun _ => 0),
    moduli (toModuli rho) = FN.toUnmarkedClass ⟨rho.val,(admissible_iff rho.val).mp rho.property⟩

/-- Full local equality of the auxiliary measure with the fixed FN measure,
using the ACTUAL finite stabilizers, including the ineffective MCG kernel.
There is exactly one factor, not an extra boundary or symmetry correction. -/
structure OrbifoldMeasureCharts {R : CofiniteSurfaceGroup} {n g : ℕ}
    (P : PeripheralSystem R.val n) {D : ReferencePants R P g} {L : Fin n → ℝ}
    (F : ClassicalFNCoordinates D L) (M : WPSource.GeometricMarkingGroup P)
    (C : InversePrecompositionAction P L M) (mu : Measure (Moduli P L)) where
  centre : ℕ → MarkedClass P L
  domain : ℕ → Set (MarkedClass P L)
  domain_open : ∀ i, IsOpen (domain i)
  centre_mem : ∀ i, centre i ∈ domain i
  stabilizer_finite : ∀ i, Finite (actualStabilizer P L C (centre i))
  invariant : ∀ i (a : actualStabilizer P L C (centre i)), move P L C a.val '' domain i = domain i
  separated : ∀ i (a : WPSource.MappingClass P M), a ∉ actualStabilizer P L C (centre i) →
    Disjoint (move P L C a '' domain i) (domain i)
  image_measurable : ∀ i, MeasurableSet (forgetMarking P L '' domain i)
  cover : (⋃ i, forgetMarking P L '' domain i) = univ
  marked_invariant : ∀ a : WPSource.MappingClass P M,
    MeasurePreserving (move P L C a) (markedFNMeasure F) (markedFNMeasure F)
  measure_eq : ∀ i,
    mu.restrict (forgetMarking P L '' domain i) =
      ((Nat.card (actualStabilizer P L C (centre i)) : ℝ≥0∞))⁻¹ •
        ((markedFNMeasure F).restrict (domain i)).map (forgetMarking P L)

/-- A reweighted measure cannot satisfy the same full local FN identities.
This is an equality of entire measures, not merely their total masses. -/
theorem measure_unique_from_fixed_charts {R : CofiniteSurfaceGroup} {n g : ℕ}
    (P : PeripheralSystem R.val n) {D : ReferencePants R P g} {L : Fin n → ℝ}
    (F : ClassicalFNCoordinates D L) (M : WPSource.GeometricMarkingGroup P)
    (C : InversePrecompositionAction P L M) {mu nu : Measure (Moduli P L)}
    (O : OrbifoldMeasureCharts P F M C mu)
    (hnu : ∀ i, nu.restrict (forgetMarking P L '' O.domain i) =
      ((Nat.card (actualStabilizer P L C (O.centre i)) : ℝ≥0∞))⁻¹ •
        ((markedFNMeasure F).restrict (O.domain i)).map (forgetMarking P L)) : mu = nu := by
  apply Measure.ext_of_iUnion_eq_univ O.cover
  intro i
  exact (O.measure_eq i).trans (hnu i).symm

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A} {B : SourceBundle A hcomplete}
  {g n : ℕ} {hs : WP.Stable g n}

/-- A normal classical source specification, not a constructed instance or
an externalized new-paper theorem. Its positive-L moduli and measures are the
actual auxiliary ones above, completely separate from old G positive fibres.
Its ZERO source is the same W0/G0, including the full original measure. -/
structure ClassicalAuxiliaryFamily (S : WPSource.ClassicalWPTypeSource B g n hs) where
  coordinates : ∀ (L : Fin n → ℝ), (∀ i, 0 ≤ L i) → ClassicalFNCoordinates S.pants L
  action : ∀ (L : Fin n → ℝ), (∀ i, 0 ≤ L i) →
    InversePrecompositionAction S.referencePeripheral L S.markingGroup
  measure : ∀ (L : Fin n → ℝ), (∀ i, 0 ≤ L i) → Measure (Moduli S.referencePeripheral L)
  finite : ∀ L hL, measure L hL univ ≠ ⊤
  charts : ∀ L hL, OrbifoldMeasureCharts S.referencePeripheral (coordinates L hL)
    S.markingGroup (action L hL) (measure L hL)
  zero : ZeroSliceIdentification S.referencePeripheral
  zero_coordinates : ∀ x : MarkedClass S.referencePeripheral (fun _ => 0),
    (coordinates (fun _ => 0) (by intro _i; rfl)).chart x = S.fn.chart (zero.marked x)
  zero_action : ∀ (a : WPSource.MappingClass S.referencePeripheral S.markingGroup)
      (x : MarkedClass S.referencePeripheral (fun _ => 0)),
    zero.marked (move S.referencePeripheral (fun _ => 0)
      (action (fun _ => 0) (by intro _i; rfl)) a x) =
        WPSource.move S.referencePeripheral S.markingAction a (zero.marked x)
  zero_measure : MeasurePreserving (S.moduli ∘ zero.moduli)
    (measure (fun _ => 0) (by intro _i; rfl)) (G.wpMeasure g n (fun _ => 0))

/-- The zero-fibre source map is DERIVED from the same literal quotient and
W0's original moduli dictionary. -/
def zeroToOriginal (S : WPSource.ClassicalWPTypeSource B g n hs) (F : ClassicalAuxiliaryFamily S) :
    Moduli S.referencePeripheral (fun _ => 0) → G.Moduli g n (fun _ => 0) :=
  S.moduli ∘ F.zero.moduli

theorem zeroToOriginal_rep (S : WPSource.ClassicalWPTypeSource B g n hs)
    (F : ClassicalAuxiliaryFamily S) (rho : MarkedRepresentation S.referencePeripheral (fun _ => 0)) :
    zeroToOriginal S F (toModuli rho) = S.moduli
      (FN.toUnmarkedClass ⟨rho.val,(F.zero.admissible_iff rho.val).mp rho.property⟩) := by
  change S.moduli (F.zero.moduli (toModuli rho)) = _
  rw [F.zero.moduli_rep]

/-- The auxiliary zero point has the SAME literal marked holonomy and cusp
labels as the original SourceBundle point; the orientation datum is inherited
from W0, not inferred from a metric-only intrinsic inclusion. -/
theorem zero_same_labelled_source (S : WPSource.ClassicalWPTypeSource B g n hs)
    (F : ClassicalAuxiliaryFamily S) (rho : MarkedRepresentation S.referencePeripheral (fun _ => 0)) :
    IsSameLabelledSource S.referencePeripheral
      ⟨rho.val,(F.zero.admissible_iff rho.val).mp rho.property⟩
      (B.group g n hs (zeroToOriginal S F (toModuli rho)))
      ((S.sourceCusps (zeroToOriginal S F (toModuli rho))).peripheral) := by
  rw [zeroToOriginal_rep]
  exact S.sameSource ⟨rho.val,(F.zero.admissible_iff rho.val).mp rho.property⟩

theorem zero_source_lintegral (S : WPSource.ClassicalWPTypeSource B g n hs)
    (F : ClassicalAuxiliaryFamily S) (f : G.Moduli g n (fun _ => 0) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ X, f (zeroToOriginal S F X) ∂F.measure (fun _ => 0) (by intro _i; rfl)) =
      ∫⁻ X, f X ∂G.wpMeasure g n (fun _ => 0) :=
  F.zero_measure.lintegral_comp hf

end WP.V5.Local.BorderedWP
