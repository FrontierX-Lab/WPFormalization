import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceTree

/-! Joint Fenchel–Nielsen sections through every change of boundary type. -/


noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Local.CuspLabels WP.V5.Local.CoreMarking WP.V5.Local.MarkedReference
open WP.V5.CutComponentFamily WP.V5.GenuineChildCut WP.V5.ReindexedCut
open WP.V5.Spectral.ActualCuspCountProof WP.V5.ActualCutFibre WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory MarkedCut
open WP.Geometry.HyperbolicCusps
open BorderedWP.TraceCoordinates (actual_original_pants_representations_conjugate)

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  (E : ReferencePants R P g)

local notation "I" => Fin (pantsDimension g n)
local notation "Γ" => R.val
local notation "A" => E.axis
local notation "V" => Vertex Γ A

open WP.V5.Stage1.CoherentLift WP.V5.Local.WordMinimum GoldmanTwins
open Holonomy Holonomy.Goldman Holonomy.Goldman.Periods
local notation "T" => dualGraph Γ A
local notation "W" j:max => originalLiftedWall Γ A j 1


open BorderedWP
def panel (j : I) : Panel E j := (panel_exists E j).some

def calibratedFN {T₀ : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates E T₀) :
    BorderedWP.ClassicalFNCoordinates E T₀ :=
  observedFN F (fun j => (panel E j).around F)

theorem calibrated_measure {T₀ : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates E T₀) :
    BorderedWP.markedFNMeasure (calibratedFN E F) = BorderedWP.markedFNMeasure F :=
  observed_measure F (fun j => (panel E j).around F)

variable {X : Type*} [TopologicalSpace X] {L : X → Fin n → ℝ}
  (F : ∀ x, BorderedWP.ClassicalFNCoordinates E (L x))

theorem joint_section (i : I) (hL : Continuous L)
    (z : X → PositiveFNDomain g n) (hz : Continuous z) :
    ∃ ρ : ∀ x, BorderedWP.MarkedRepresentation P (L x),
      Continuous (fun x => (ρ x).val) ∧
      ∀ x, (calibratedFN E (F x)).chart (BorderedWP.toMarkedClass (ρ x)) = z x := by
  let l := classicalLift (Deck Γ) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck Γ) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Γ) R.val.property.2
  obtain ⟨R₃,P₃,D₃,_⟩ := exists_actual_reference_pants_with_cuff_lengths 0 3 (by decide)
    ⟨fun _ => 1,fun _ => zero_lt_one⟩ (fun _ => 0)
  let C (x) := calibratedFN E (F x)
  let r (x) := rep ((C x).chart.symm (z x))
  have hr (x) : (C x).chart (BorderedWP.toMarkedClass (r x)) = z x :=
    (congrArg (C x).chart (rep_class _)).trans ((C x).chart.apply_symm_apply _)
  have hv := continuous_subtype_val.comp hz
  have he (j : I) : Continuous fun x => physicalLength ((r x).val.hom (A j).deck) := by
    refine ((continuous_apply j).comp (continuous_fst.comp hv)).congr ?_
    intro x
    change (z x).val.1 j = _
    rw [← hr x]
    exact (C x).actualLength (r x) j
  have ht (j : I) : Continuous (fun x => axialDistance ((panel E j).first (F x))
      ((panel E j).second (F x)) (BorderedWP.toMarkedClass (r x))) := by
    refine ((continuous_apply j).comp (continuous_snd.comp hv)).congr ?_
    intro x
    change (z x).val.2 j = _
    rw [← hr x]
    rfl
  have hc := chamber_exists E r l R₃ P₃ D₃ hL he
  obtain ⟨U,hU⟩ := tree_words E r F (panel E) hc ht i
  refine ⟨fun x => markedFrickeConjugate (U x)⁻¹ (r x),?_,?_⟩
  · apply continuous_induced_rng.mpr
    refine continuous_pi fun b => (hU b).congr ?_
    intro x
    change _ = (markedFrickeConjugate _ _).val.hom b
    rw [markedFrickeConjugate_hom,inv_inv]
  intro x
  rw [toMarkedClass_markedFrickeConjugate]
  exact hr x

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
