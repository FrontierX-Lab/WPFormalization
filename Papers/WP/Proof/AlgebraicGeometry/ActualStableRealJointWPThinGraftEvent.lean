import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedCriterion

/-! An unweighted simultaneous short-word event on the original surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open MeasureTheory Filter Set Function
open scoped ENNReal UpperHalfPlane

namespace Graft

abbrev Tests (S : Fixed) := Set (S.Words → ℝ)

variable {S T : Fixed}

def lengths (y : S.X) (v : S.Words) := (readWords y v).2

theorem measurable_lengths : Measurable (lengths (S := S)) :=
  measurable_pi_iff.mpr fun i => (read_measurable i).snd

def event (B : Tests S) : Set S.Q := {q | lengths (S.section_exists.choose q) ∈ B}

theorem event_meas {B : Tests S} (h : MeasurableSet B) :
    MeasurableSet (event B) :=
  h.preimage (measurable_lengths.comp S.section_exists.choose_spec.1)

def Invariant (B : Tests S) : Prop :=
  ∀ (d : S.Words → ℝ) (a : S.G), (fun v => d (a • v)) ∈ B ↔ d ∈ B

theorem on_orbit {B : Tests S} (h : Invariant B) (a : S.G) (y : S.X) :
    lengths (a • y) ∈ B ↔ lengths y ∈ B := by
  have he : lengths (a • y) = (fun v => lengths y (a⁻¹ • v)) := by
    funext v
    unfold lengths
    rw [← readWords_move,inv_inv]
  rw [he]
  exact h _ _

theorem on_proj {B : Tests S} (h : Invariant B) (y : S.X) :
    S.proj y ∈ event B ↔ lengths y ∈ B := by
  obtain ⟨a,ha⟩ := (S.orbit _ y).mp (S.section_exists.choose_spec.2 (S.proj y))
  change _ ∈ B ↔ _
  have hh := on_orbit h a (S.section_exists.choose (S.proj y))
  rw [ha] at hh
  exact hh.symm

def graft (w : S.Words) (R : ℝ) (e : T.Words → S.Words) (B : Tests T) : Tests S :=
  {d | ∃ a : S.G, d (a • w) ∈ Ioo 0 R ∧ (fun v => d (a • e v)) ∈ B}

theorem measurable_graft (w : S.Words) (R : ℝ) (e : T.Words → S.Words) {B : Tests T}
    (h : MeasurableSet B) : MeasurableSet (graft w R e B) := by
  rw [graft,ofPred_exists]
  exact MeasurableSet.iUnion fun a =>
    (measurableSet_Ioo.preimage (measurable_pi_apply _)).inter
      (h.preimage (measurable_pi_iff.mpr fun _ => measurable_pi_apply _))

theorem invariant_graft (w : S.Words) (R : ℝ) (e : T.Words → S.Words) (B : Tests T) :
    Invariant (graft w R e B) := by
  intro d a
  constructor
  · rintro ⟨b,hb,hc⟩
    exact ⟨a*b,by rw [mul_smul]; exact hb,by simp_rw [mul_smul]; exact hc⟩
  rintro ⟨b,hb,hc⟩
  refine ⟨a⁻¹*b,?_,?_⟩
  · simpa only [mul_smul,smul_inv_smul] using hb
  simpa only [mul_smul,smul_inv_smul] using hc

end Graft

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
