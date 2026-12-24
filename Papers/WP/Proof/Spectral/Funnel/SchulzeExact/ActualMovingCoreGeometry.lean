import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualMarkedPositiveWaistWall
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPositiveCoreTopology
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualWaistRadialPlateaus
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompleteStableEndCutoff
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralMovingCoreInterior
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralMovingCoreExterior
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralMarkedCutoffDistance

/-! The original positive convex core, the common effective-group
core, and the signed stable physical half-plane agree on the marked side. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Spectral.PrimitiveBlocks WP.V5.Stage1.FunnelSmoothFamily
open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification AxisClassification CyclicCoordinates
open WP.Geometry.HyperbolicCusps WP.V5.Spectral.FunnelEnergyProof WP.V5.Stage1

/-- The physical convex core is the same axes hull as that of the
literal effective source matrices at every positive waist. -/
theorem literal_effective_core_group_positive_eq (s : ℝ≥0) (hs : 0 < s.val) :
    literalEffectiveCoreGroup s = (sourceParabolicAtWaist s.val hs).val.group := by
  change (sourceGroup s).map (QuotientGroup.mk' (Subgroup.center SL(2,ℝ))) =
    (sourcePSLHom (sourceParameter s)).range
  rw [sourcePSLHom_range]
  rfl

set_option maxHeartbeats 1200000 in
/-- The actual marked exterior is detected by the moving deck
half-planes, and the stable inward physical coordinate is nonnegative
on the actual retained core. -/
theorem actual_positive_moving_core_geometry (s : ℝ≥0) (hs : 0 < s.val) :
    let C := coreDomain (literalEffectiveCoreGroup s)
    Invariant (sourceGroup s) C ∧
    (∀ x : ℍ, (s,x) ∈ literalMovingExterior ↔ x ∉ C) ∧
    ∀ a t, literalPositivePinchingPoint s.val hs a t ∈ C → 0 ≤ a := by
  dsimp only
  let t : Waist := ⟨s.val,hs⟩
  let Λ := sourceParabolicAtWaist s.val hs
  let Γ := sourceGroup s
  let C := coreDomain Λ.val.group
  let l := literalWaistLift t
  let : IsCancelSMul (Deck Λ) ℍ :=
    parabolicSurfaceGroup_free _ (source_waist_parameter_gt_two s.val hs)
  let : DiscreteTopology (Deck Λ) := Λ.property.1
  have hGeo := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Λ) l
    (sourceParabolicAtWaist_fg _ hs) (sourceParabolicAtWaist_noncyclic _ hs)
  obtain ⟨o,ho⟩ := hGeo.1
  have hInv : Invariant Γ C := FGCore.core_invariant (Deck Λ) l
  have hc := coreDomain_closed Λ.val.group
  have hconv := coreDomain_convex Λ.val.group
  have hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1 :=
    (literal_positive_core_exact_topological_type t).2.2.2.2.2
  obtain ⟨hγ,i,hi,_,hLen⟩ := exists_actual_marked_positive_waist_wall t
  have hMat := original_marked_pinching_word_readout s
  have hA := actual_literal_positive_marked_hyperbolic s (fun h => hs.ne' (by simpa [h]))
  have hLen' := actual_literal_positive_marked_length s hs
  have hAxis : range (hyperbolicAxis (literalPinchingMarkedWord s.val) hA) = i.val := by
    have hAxisEq : ∀ (A B : SL(2,ℝ)), A = B →
        ∀ (hA : 2 < |Matrix.trace A.val|) (hB : 2 < |Matrix.trace B.val|),
          range (hyperbolicAxis A hA) = range (hyperbolicAxis B hB) := by
      rintro A B rfl hA hB
      rfl
    exact (hAxisEq _ _ hMat hγ hA).symm.trans hi
  have hParabolic : parabolicA (2*Real.cosh (s.val/4)) ∈ Γ := by
    change parabolicA _ ∈ twoParabolicSLGroup _
    exact Subgroup.subset_closure (by simp)
  rw [literal_effective_core_group_positive_eq s hs]
  refine ⟨hInv,fun x => mem_literalMovingExterior_of_actual_core_compl s hs hA hLen'
    C hconv hInv hc hGeo.2.1 o ho i hAxis hOne x,?_⟩
  intro a v hx
  apply le_of_not_gt
  intro ha
  have hOut := (original_positive_marked_wall_side_of_parabolic s.val hs hA hLen'
    Γ C hconv hInv o ho i hAxis hParabolic (literal_positive_pinching_point_outside_axis_iff s hs) a v).mpr ha
  exact (not_lt_of_ge (wall_inside_nonneg C hconv o ho i _ hx)) hOut

/-- On the actual retained positive core, the stable area coordinate
equals the genuine primitive displacement readout. -/
theorem actual_positive_moving_core_area_of_displacement (s : ℝ≥0) (hs : 0 < s.val)
    (a t : ℝ) (hx : literalPositivePinchingPoint s.val hs a t ∈ coreDomain (literalEffectiveCoreGroup s)) :
    let x := literalPositivePinchingPoint s.val hs a t
    let A := literalPinchingMarkedWord s.val
    literalMarkedAreaOfDisplacement s (dist x (A • x)) = a ∧ dist x (A • x) ≤ s.val + a := by
  intro x A
  have hNonneg := (actual_positive_moving_core_geometry s hs).2.2 a t hx
  have hA : 2 < |Matrix.trace A.val| :=
    actual_literal_positive_marked_hyperbolic s (fun h => hs.ne' (by simpa [h]))
  have hLen' : translationLength A = s.val := actual_literal_positive_marked_length s hs
  have hAbs := original_positive_marked_stable_area_abs s.val hs hA hLen' s.val
    (abs_of_nonneg s.property) a t
  dsimp only at hAbs
  rw [abs_mul,abs_of_nonneg s.property,abs_of_nonneg hNonneg] at hAbs
  refine ⟨(literal_positive_marked_areaOfDisplacement s A hA hLen' x).trans hAbs,?_⟩
  have h := (actual_waist_scaled_transverse_displacement_bounds A hA x).2
  rw [hLen',hAbs] at h
  exact h

end WP.V5.Spectral.SchulzeExact
