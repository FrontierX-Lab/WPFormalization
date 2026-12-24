import Papers.WP.Proof.Local.WeilPetersson.LabelledCusps
import Papers.WP.Proof.Local.Joint.SourceBundle

/-! An uninstantiated, ordinary classical identification of the original WP
source. The FN measure is fixed, the group/action are actual geometric/inner
ones, the moduli map is the full marked quotient, and each source cusp label
is matched to a literal end. No local/statistical limit, tuple identity,
concentration estimate or spectral result is an interface field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open scoped UpperHalfPlane MatrixGroups ENNReal
open Set MeasureTheory
namespace WP.V5.Local.WPSource
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint WP.External
open WP.External.HyperbolicPacking

def quotientToModuli {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    {X : Type v} [MeasurableSpace X] (e : UnmarkedClass P ≃ᵐ X) : MarkedClass P → X :=
  e ∘ forgetMarking P

theorem measurable_quotientToModuli {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) {X : Type v} [MeasurableSpace X]
    (e : UnmarkedClass P ≃ᵐ X) : Measurable (quotientToModuli P e) :=
  e.measurable.comp (measurable_forgetMarking P)

/-- Countable genuine finite-isotropy quotient charts. The measure parameter
is the original source measure to be identified, not a chosen density.
Stabilizers come from the actual inverse-precomposition MCG action and include
its ineffective kernel. Their local factor is used exactly once. -/
structure OrbifoldMeasureCharts {R : CofiniteSurfaceGroup} {n g : ℕ}
    (P : PeripheralSystem R.val n) {D : ReferencePants R P g}
    (F : ClassicalFNCoordinates D) (M : GeometricMarkingGroup P)
    (C : InversePrecompositionAction P M)
    {X : Type v} [MeasurableSpace X] (e : UnmarkedClass P ≃ᵐ X) (mu : Measure X) where
  centre : ℕ → MarkedClass P
  domain : ℕ → Set (MarkedClass P)
  domain_open : ∀ i, IsOpen (domain i)
  centre_mem : ∀ i, centre i ∈ domain i
  stabilizer_finite : ∀ i, Finite (actualStabilizer P C (centre i))
  invariant : ∀ i (a : actualStabilizer P C (centre i)),
    move P C a.val '' domain i = domain i
  separated : ∀ i (a : MappingClass P M), a ∉ actualStabilizer P C (centre i) →
    Disjoint (move P C a '' domain i) (domain i)
  image_measurable : ∀ i, MeasurableSet (quotientToModuli P e '' domain i)
  cover : (⋃ i, quotientToModuli P e '' domain i) = univ
  marked_invariant : ∀ a : MappingClass P M,
    MeasurePreserving (move P C a) (markedFNMeasure F) (markedFNMeasure F)
  measure_eq : ∀ i,
    mu.restrict (quotientToModuli P e '' domain i) =
      ((Nat.card (actualStabilizer P C (centre i)) : ℝ≥0∞))⁻¹ •
        ((markedFNMeasure F).restrict (domain i)).map (quotientToModuli P e)

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hcomplete : CompleteAmbient A}

/-- All data and proof fields are independently classical geometry or full
measure identification, on one stable complete-cusped source type.
No inhabitant is supplied. In particular this is not a theorem about every
weak G satisfying only the existing total-volume polynomial. -/
structure ClassicalWPTypeSource (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) where
  reference : CofiniteSurfaceGroup
  referencePeripheral : PeripheralSystem reference.val n
  pants : ReferencePants reference referencePeripheral g
  fn : ClassicalFNCoordinates pants
  markingGroup : GeometricMarkingGroup referencePeripheral
  markingAction : InversePrecompositionAction referencePeripheral markingGroup
  orbitDictionary : OrbitDictionary referencePeripheral
  moduli : UnmarkedClass referencePeripheral ≃ᵐ G.Moduli g n (fun _ => 0)
  sourceCusps : ∀ X : G.Moduli g n (fun _ => 0), LabelledCuspGeometry (B.group g n hs X) n
  sameSource : ∀ rho : MarkedRepresentation referencePeripheral,
    IsSameLabelledSource referencePeripheral rho
      (B.group g n hs (moduli (toUnmarkedClass rho)))
      ((sourceCusps (moduli (toUnmarkedClass rho))).peripheral)
  charts : OrbifoldMeasureCharts referencePeripheral fn markingGroup markingAction moduli
    (G.wpMeasure g n (fun _ => 0))

namespace ClassicalWPTypeSource
variable {B : SourceBundle A hcomplete} {g n : ℕ} {hs : WP.Stable g n}
  (S : ClassicalWPTypeSource B g n hs)

/-- The source map is derived; it is not another independently chosen field. -/
def q : MarkedClass S.referencePeripheral → G.Moduli g n (fun _ => 0) :=
  quotientToModuli S.referencePeripheral S.moduli

@[simp] theorem q_rep (rho : MarkedRepresentation S.referencePeripheral) :
    S.q (toMarkedClass rho) = S.moduli (toUnmarkedClass rho) := rfl

theorem q_measurable : Measurable S.q :=
  measurable_quotientToModuli S.referencePeripheral S.moduli

end ClassicalWPTypeSource

/-- The classical source parameter for all stable types. Its construction
and all classical proof instances remain explicit stage-two obligations.
Stage-one statistical theorem statements may assume this parameter while
keeping all new statistical conclusions outside the interface. -/
structure ClassicalWPSource (B : SourceBundle A hcomplete) where
  typeData : ∀ (g n : ℕ) (hs : WP.Stable g n), ClassicalWPTypeSource B g n hs

end WP.V5.Local.WPSource
