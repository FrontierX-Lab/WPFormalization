import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceChart

/-! The same marked chart varies continuously in all boundary lengths. -/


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



variable {X : Type*} [TopologicalSpace X] {L : X → Fin n → ℝ}
    (ρ : ∀ x, BorderedWP.MarkedRepresentation P (L x))


open WP.V5.Local.WPSource BorderedWP
variable (F : ∀ x, BorderedWP.ClassicalFNCoordinates E (L x))

theorem probe_read (h : Continuous fun x => (ρ x).val) (j : I) (b : Deck Γ) (s : Slot) :
    Continuous (fun x =>
      ((panel E j).first (F x)).read (b,s) (BorderedWP.toMarkedClass (ρ x))) := by
  let p (x) := (panel E j).first (F x)
  have he (d : Deck Γ) : Continuous fun x => (ρ x).val.hom d :=
    (continuous_representation_evaluation R d).comp h
  have hg : Continuous (fun x => gauge (p x) (ρ x)) :=
    continuous_probe (he (A j).deck)
      (he ((panel E j).v * (A j).deck * (panel E j).v⁻¹))
      (fun x => (p x).second _) (fun x => gauge_unit (p x) (ρ x))
  apply ((test_continuous s).comp ((hg.inv.mul (he b)).mul hg)).congr
  intro x
  simp only [Pair.read,gauge_spec,Function.comp_apply,Pi.mul_apply,Pi.inv_apply]
  rfl

theorem joint_read (h : Continuous fun x => (ρ x).val) :
    Continuous (fun x => (calibratedFN E (F x)).chart (BorderedWP.toMarkedClass (ρ x))) := by
  let f (x) := BorderedWP.toMarkedClass (ρ x)
  let u (j : I) (x) := (panel E j).first (F x)
  let v (j : I) (x) := (panel E j).second (F x)
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  apply Continuous.prodMk
  · refine continuous_pi fun j => ?_
    have hu : Continuous (fun x => axisSquare (u j x) (f x)) :=
      probe_read E ρ F h j (A j).deck (0,0,0,0)
    have he (x) : axisSquare (u j x) (f x) = Real.exp (cuff E j (f x)) :=
      axis_exp (F x) ((panel E j).around (F x)).1.2.1 _
    refine (hu.log (fun x => (he x).trans_ne (Real.exp_ne_zero _))).congr ?_
    intro x
    rw [he,Real.log_exp]
    exact (Origin.chart_length (F x) _ _).symm
  refine continuous_pi fun j => ?_
  have hv : Continuous (fun x => upperSquare (u j x) (v j x) (f x)) :=
    probe_read E ρ F h j ((panel E j).w * (A j).deck * (panel E j).w⁻¹) (0,1,0,1)
  exact (hv.log (fun x => (upper_square_pos ((panel E j).around (F x)).1.1 _).ne')).div_const 2

variable (M : GeometricMarkingGroup P)

theorem joint_read_move (h : Continuous fun x => (ρ x).val) (a : MappingClass P M) :
    Continuous (fun x => (calibratedFN E (F x)).chart
      (move P (L x) (actualBorderedInversePrecompositionAction P (L x) M) a
        (BorderedWP.toMarkedClass (ρ x)))) := by
  let _ : M.inner.Normal := M.inner_normal
  have hsur : Surjective (mappingClassOf P M) := QuotientGroup.mk'_surjective M.inner
  obtain ⟨b,rfl⟩ := hsur a
  let B x := actualBorderedInversePrecompositionAction P (L x) M
  let η (x) : BorderedWP.MarkedRepresentation P (L x) :=
    ⟨precompose P (L x) b (ρ x),(B x).admissible b (ρ x)⟩
  have hη : Continuous (fun x => (η x).val) := by
    apply continuous_induced_rng.mpr
    exact continuous_pi fun d => (continuous_representation_evaluation R (b.val.symm d)).comp h
  apply (joint_read E η F hη).congr
  intro x
  exact congrArg _ ((B x).on_representatives b (ρ x)).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
