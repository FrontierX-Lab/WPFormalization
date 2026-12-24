import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceTupleOrbit
import Papers.WP.Proof.Local.GenuineCutModuli.ActualParentOrbifoldCover

/-! The actual marked intermediate covering space for an ordered reference
cut, with the measurable forgetful map to the given original WP source. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.FN
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.BoundaryRelabelProposal

universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc}
    {g n r : ℕ} {hg : WP.Stable g n} (S : ClassicalWPTypeSource B g n hg)
    (b : Fin r → Deck S.reference.val)

local notation "M" => MarkedClass S.referencePeripheral
local notation "K" => MappingClass S.referencePeripheral S.markingGroup
local notation "J" => referenceOrderedTupleStabilizer S.markingGroup b

local instance markedReferenceCutAction :
    MulAction K M :=
  S.markingAction.action

/-- The quotient by precisely the stabilizer of the ordered reference word
classes under the original complete-source marking action. -/
def ReferenceOrderedCutCover := Quotient (MulAction.orbitRel J M)

instance referenceOrderedCutCoverTopology : TopologicalSpace (ReferenceOrderedCutCover S b) :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel J M)))

instance referenceOrderedCutCoverMeasurable : MeasurableSpace (ReferenceOrderedCutCover S b) :=
  borel _

instance referenceOrderedCutCoverBorel : BorelSpace (ReferenceOrderedCutCover S b) := ⟨rfl⟩

/-- The fixed marking determines its point in the ordered cut cover. -/
def markedToReferenceOrderedCutCover (x : M) : ReferenceOrderedCutCover S b := Quotient.mk _ x

theorem continuous_markedToReferenceOrderedCutCover :
    Continuous (markedToReferenceOrderedCutCover S b) := continuous_quot_mk

theorem measurable_markedToReferenceOrderedCutCover :
    Measurable (markedToReferenceOrderedCutCover S b) :=
  (continuous_markedToReferenceOrderedCutCover S b).measurable

/-- The only identifications in the intermediate cover are actual marking
changes fixing each of the prescribed ordered cuts. -/
theorem markedToReferenceOrderedCutCover_fibres (x y : M) :
    markedToReferenceOrderedCutCover S b x = markedToReferenceOrderedCutCover S b y ↔
      ∃ j : J, j • x = y := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Quotient.exact h
    exact ⟨j⁻¹, by rw [← hj, inv_smul_smul]⟩
  · rintro ⟨j, hj⟩
    refine Quotient.sound ⟨j⁻¹, ?_⟩
    change j⁻¹ • y = x
    rw [← hj, inv_smul_smul]

/-- Forget the ordered reference cuts and retain the actual unmarked complete
surface with its given source cusp labels. -/
def referenceOrderedCutForgetMarking : ReferenceOrderedCutCover S b →
    UnmarkedClass S.referencePeripheral :=
  Quotient.lift (forgetMarking S.referencePeripheral) (by
    rintro x y ⟨j, hj⟩
    exact ((S.markingAction.orbit_fibres y x).mpr ⟨j.val, hj⟩).symm)

theorem continuous_referenceOrderedCutForgetMarking :
    Continuous (referenceOrderedCutForgetMarking S b) := by
  exact continuous_quot_lift _ (continuous_forgetMarking S.referencePeripheral)

/-- The forgetful map physically lands in the very same original moduli
space carrying the given WP measure. -/
def referenceOrderedCutToOriginal (x : ReferenceOrderedCutCover S b) : G.Moduli g n (fun _ => 0) :=
  S.moduli (referenceOrderedCutForgetMarking S b x)

theorem measurable_referenceOrderedCutToOriginal : Measurable (referenceOrderedCutToOriginal S b) :=
  S.moduli.measurable.comp (continuous_referenceOrderedCutForgetMarking S b).measurable

@[simp] theorem referenceOrderedCutToOriginal_marked (x : M) :
    referenceOrderedCutToOriginal S b (markedToReferenceOrderedCutCover S b x) = S.q x := rfl

/-- Every point above the parent source is reached by a prescribed coset
representative from the same original marking. -/
theorem referenceOrderedCutCover_exists_coset (x : M) (z : ReferenceOrderedCutCover S b)
    (hz : referenceOrderedCutToOriginal S b z = S.q x) :
    ∃ c : K ⧸ J, markedToReferenceOrderedCutCover S b (c.out⁻¹ • x) = z := by
  induction z using Quotient.inductionOn with
  | _ y =>
    change referenceOrderedCutToOriginal S b (markedToReferenceOrderedCutCover S b y) = S.q x at hz
    rw [referenceOrderedCutToOriginal_marked] at hz
    have he : forgetMarking S.referencePeripheral x = forgetMarking S.referencePeripheral y :=
      S.moduli.injective hz.symm
    obtain ⟨k, hk⟩ := (S.markingAction.orbit_fibres x y).mp he
    let c : K ⧸ J := QuotientGroup.mk k⁻¹
    have hJ : c.out⁻¹ * k⁻¹ ∈ J := QuotientGroup.eq.mp (Quotient.out_eq c)
    let j : J := ⟨c.out⁻¹ * k⁻¹, hJ⟩
    refine ⟨c, (markedToReferenceOrderedCutCover_fibres S b _ _).mpr ⟨j⁻¹, ?_⟩⟩
    change (c.out⁻¹ * k⁻¹)⁻¹ • (c.out⁻¹ • x) = y
    rw [← mul_smul, mul_inv_rev, inv_inv, inv_inv, mul_inv_cancel_right]
    exact hk

/-- Actual source integration over the ordered cover with a fixed marked
measure identification for its local charts. -/
theorem referenceOrderedCutCover_lintegral
    (η : Measure (ReferenceOrderedCutCover S b))
    (D : MeasuredOrbitCharts J (markedFNMeasure S.fn) (markedToReferenceOrderedCutCover S b) η) :
    ∃ σ : G.Moduli g n (fun _ => 0) → M, Measurable σ ∧ Function.RightInverse σ S.q ∧
      ∀ (f : ReferenceOrderedCutCover S b → ℝ≥0∞), Measurable f →
        Measurable (fun q => ∑' c : K ⧸ J, f (markedToReferenceOrderedCutCover S b (c.out⁻¹ • σ q))) ∧
        (∫⁻ q, ∑' c : K ⧸ J, f (markedToReferenceOrderedCutCover S b (c.out⁻¹ • σ q))
          ∂G.wpMeasure g n (fun _ => 0)) = ∫⁻ z, f z ∂η :=
  S.actualSource_orbifoldCover_lintegral J (markedToReferenceOrderedCutCover S b)
    (referenceOrderedCutToOriginal S b) (measurable_markedToReferenceOrderedCutCover S b)
    (measurable_referenceOrderedCutToOriginal S b) (fun x => (referenceOrderedCutToOriginal_marked S b x).symm)
    (markedToReferenceOrderedCutCover_fibres S b) η D

universe z

open _root_.Topology

/-- A function invariant under the actual original ordered stabilizer
reads consistently on the genuine ordered quotient. -/
def referenceOrderedCutLift {T : Type z} (f : M → T)
    (hf : ∀ (j : J) (x : M), f (j • x) = f x) : ReferenceOrderedCutCover S b → T :=
  Quotient.lift f (by
    rintro x y ⟨j,hj⟩
    rw [← hj,hf])

@[simp] theorem referenceOrderedCutLift_marked {T : Type z} (f : M → T)
    (hf : ∀ (j : J) (x : M), f (j • x) = f x) (x : M) :
    referenceOrderedCutLift S b f hf (markedToReferenceOrderedCutCover S b x) = f x := rfl

/-- The original marked projection is a quotient map for the actual
ordered cover topology. -/
theorem isQuotientMap_markedToReferenceOrderedCutCover :
    IsQuotientMap (markedToReferenceOrderedCutCover S b) := isQuotientMap_quot_mk

end WP.V5.GenuineChildCut
