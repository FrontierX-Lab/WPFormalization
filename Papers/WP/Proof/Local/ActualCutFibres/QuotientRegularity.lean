import Papers.WP.Proof.Local.ActualCutFibres.ImageBorel
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Actual quotient regularity bookkeeping. Projection Borel/surjectivity and
Source9's MARKED standard-Borel consequence are proved. Raw-domain standard
Borel and the UNMARKED quotient's countable separation are left as precise
uninhabited goals; no generic Quot sigma or new ordinary admission is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Topology TopologicalSpace Function
open scoped ENNReal
namespace WP.V5.ActualCutFibres
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource

/-- Reuse a genuine measurable equivalence, with its original sigma algebras;
the compatible Polish topology is used only to prove standard-Borel status. -/
theorem standardBorel_of_measurableEquiv {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] (e : X ≃ᵐ Y) : StandardBorelSpace X := by
  let := upgradeStandardBorel Y
  let : TopologicalSpace X := TopologicalSpace.induced e inferInstance
  let : BorelSpace X := e.measurableEmbedding.borelSpace ⟨rfl⟩
  let : PolishSpace X := e.toEquiv.polishSpace_induced
  infer_instance

theorem measurableSet_lengthFace (n : ℕ) (Z : Set (Fin n)) :
    MeasurableSet {L : Fin n → ℝ | ∀ i, (i∈Z → L i=0) ∧ (i∉Z → 0<L i)} := by
  classical
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i∈Z
  · simpa [hi] using (isClosed_eq (continuous_apply i) continuous_const).measurableSet
  · simpa [hi] using (isOpen_lt continuous_const (continuous_apply i)).measurableSet

theorem lengthFace_standardBorel (n : ℕ) (Z : Set (Fin n)) :
    StandardBorelSpace (LengthFace n Z) := (measurableSet_lengthFace n Z).standardBorel

theorem positiveFN_standardBorel (g n : ℕ) : StandardBorelSpace (PositiveFNDomain g n) :=
  (fnPositiveCone_open g n).measurableSet.standardBorel

section Projections
variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
attribute [local instance] totalRepresentationMeasurable totalRepresentationBorel

def totalQuotientProjection (Z : Set (Fin n)) : TotalRepresentation P Z → TotalModuli P Z :=
  Quot.mk (@TotalMarkingOrbit R n P Z)

theorem continuous_totalQuotientProjection (Z : Set (Fin n)) :
    Continuous (totalQuotientProjection P Z) := continuous_quot_mk

theorem measurable_totalQuotientProjection (Z : Set (Fin n)) :
    @Measurable (TotalRepresentation P Z) (TotalModuli P Z)
      (borel (TotalRepresentation P Z)) (borel (TotalModuli P Z))
      (fun rho : TotalRepresentation P Z => totalQuotientProjection P Z rho) :=
  (continuous_totalQuotientProjection P Z).measurable

theorem surjective_totalQuotientProjection (Z : Set (Fin n)) :
    Surjective (totalQuotientProjection P Z) := by
  intro X
  induction X using Quot.inductionOn with
  | h rho => exact ⟨rho,rfl⟩

/-- Precise RAW-domain regularity goal. No inhabitant is asserted here. -/
def RawTotalStandardBorelTarget (Z : Set (Fin n)) : Prop :=
  @StandardBorelSpace (TotalRepresentation P Z) (borel (TotalRepresentation P Z))

/-- The UNMARKED target condition, distinct from Source9's MARKED chart.
No inhabitant or ordinary leaf is asserted here. -/
def UnmarkedTotalSeparatedTarget (Z : Set (Fin n)) : Prop :=
  @MeasurableSpace.CountablySeparated (TotalModuli P Z) (borel (TotalModuli P Z))

/-- Exact Mathlib reduction of Goal2 to its two real normal regularity
conditions. These conditions are NOT inferred from projection surjectivity. -/
theorem totalQuotientBorel_of_standard_sources (Z : Set (Fin n))
    (hRaw : RawTotalStandardBorelTarget P Z) (hSep : UnmarkedTotalSeparatedTarget P Z) :
    TotalQuotientBorelTarget P Z := by
  let : StandardBorelSpace (TotalRepresentation P Z) := hRaw
  let : MeasurableSpace.CountablySeparated (TotalModuli P Z) := hSep
  exact (measurable_totalQuotientProjection P Z).map_measurableSpace_eq
    (surjective_totalQuotientProjection P Z)

/-- Goal1 is consumed from its actual proof. Only the original quotient
Borel equality remains as a normal geometric obligation. -/
theorem totalScalar_measurable_of_quotient_borel
    (Phi : {Gamma : SurfaceGroup //
      (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty} → ℝ≥0∞)
    (hPhi : ∀ Gamma Delta q,
      Gamma.val.val.group.map (MulAut.conj q).toMonoidHom = Delta.val.val.group →
        Phi Gamma=Phi Delta)
    (hPhiMeas : Measurable Phi) (Z : Set (Fin n))
    (hQuot : TotalQuotientBorelTarget P Z) :
    TotalScalarBorelTarget P Phi hPhi Z :=
  totalScalar_measurable_of_normal_goals P Phi hPhi hPhiMeas Z
    (totalGroupMapBorel_proved P Z) hQuot

/-- No image-map assumption or selected holonomy family is added. These
two exact ordinary regularity conditions are still unproved here. -/
theorem totalScalar_measurable_of_standard_sources
    (Phi : {Gamma : SurfaceGroup //
      (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty} → ℝ≥0∞)
    (hPhi : ∀ Gamma Delta q,
      Gamma.val.val.group.map (MulAut.conj q).toMonoidHom = Delta.val.val.group →
        Phi Gamma=Phi Delta)
    (hPhiMeas : Measurable Phi) (Z : Set (Fin n))
    (hRaw : RawTotalStandardBorelTarget P Z)
    (hSep : UnmarkedTotalSeparatedTarget P Z) :
    TotalScalarBorelTarget P Phi hPhi Z :=
  totalScalar_measurable_of_quotient_borel P Phi hPhi hPhiMeas Z
    (totalQuotientBorel_of_standard_sources P Z hRaw hSep)

end Projections

section MarkedSource
universe u v w
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {g n : ℕ} {hs : WP.Stable g n} (S : ClassicalWPTypeSource B g n hs)
  (D : ClassicalBorderedTypeSource S) (Z : Set (Fin n)) (J : JointBorderedTypeSource D Z)
include D J

/-- Source9 genuinely supplies MARKED standard-Borel structure. This is not
a claim about the raw representation locus or the UNMARKED quotient. -/
theorem totalMarked_standardBorel_of_joint :
    StandardBorelSpace (TotalMarkedClass S.referencePeripheral Z) := by
  let : StandardBorelSpace (LengthFace n Z) := lengthFace_standardBorel n Z
  let : StandardBorelSpace (PositiveFNDomain g n) := positiveFN_standardBorel g n
  exact standardBorel_of_measurableEquiv J.chart

theorem totalMarked_countablySeparated_of_joint :
    MeasurableSpace.CountablySeparated (TotalMarkedClass S.referencePeripheral Z) := by
  let := totalMarked_standardBorel_of_joint S D Z J
  infer_instance

end MarkedSource
end WP.V5.ActualCutFibres
