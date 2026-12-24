import Papers.WP.Proof.Local.BorderedSource.ReferenceJordanChart
import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkingCircleTransport
import Papers.WP.Proof.Topology.PlanarMarkedJordanChange

/-! Match the marked words of two original axes with the same bounded
cusp partition on the actual common filled reference plane. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.BorderedSource

open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicCusps WP.V5.Spectral.ActualCuspCountProof
open WP.Topology.PlanarMarkedJordanChange

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val (n+1))
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {L : Fin (n+1) → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)

local notation "Old" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
local notation "Q" => FilledPoint l.group
local notation "e" => peripheralCuspClassEquiv R.val l P
local notation "root" => newPoint l.group (e (Fin.last n))
local notation "T" => {p : Q // p ≠ root}
local notation "Γ" => BorderedWP.markedImage ρ
local notation "Eₐ" => markedReferenceDeckEquiv ρ

private def periodicPulledAxis (W : ℍ ≃ₜ ℍ) (b : PSLAxis Γ) : C(ℝ,ℍ) :=
  ⟨fun t => W.symm (b.axis (t*b.period)),
    W.symm.continuous.comp (b.isometry.continuous.comp (continuous_id.mul continuous_const))⟩

private theorem periodicPulledAxis_translates
    (W : ℍ ≃ₜ ℍ) (hW : ∀ (d : Deck R.val) (z : ℍ), W (d • z) = Eₐ d • W z)
    (b : PSLAxis Γ) (t : ℝ) :
    periodicPulledAxis P ρ W b (t+1) = ((Eₐ).symm b.deck : PSL2) • periodicPulledAxis P ρ W b t := by
  apply W.injective
  change W (W.symm (b.axis ((t+1)*b.period))) =
    W (((Eₐ).symm b.deck : PSL2) • W.symm (b.axis (t*b.period)))
  rw [W.apply_symm_apply]
  calc
    b.axis ((t+1)*b.period) = (b.deck : PSL2) • b.axis (t*b.period) := by
      rw [show (t+1)*b.period = t*b.period+b.period from by ring, ←b.translates]
    _ = W (((Eₐ).symm b.deck : PSL2) • W.symm (b.axis (t*b.period))) := by
      rw [show W (((Eₐ).symm b.deck : PSL2) • W.symm (b.axis (t*b.period))) =
          (Eₐ ((Eₐ).symm b.deck) : PSL2) • W (W.symm (b.axis (t*b.period))) from hW _ _,
        W.apply_symm_apply,MulEquiv.apply_symm_apply]

private theorem referenceAxisPlaneLoop_nonmark
    (H : Old ≃ₜ OrbitSurface Γ) (D : T ≃ₜ ℂ) (b : PSLAxis Γ) (i : Fin n) :
    D (labelInPlane P l i) ∉ (referenceAxisPlaneLoop P l H D b).trace := by
  rintro ⟨t,ht⟩
  have hi : D (labelInPlane P l i) ∈ range (fun x : Old => D (oldInPlane P l x)) :=
    ⟨H.symm (projection Γ (b.axis (t.val * b.period))),ht⟩
  rw [reference_old_plane_range P l D] at hi
  exact hi (mem_range_self i)

private theorem referenceAxisPlaneLoop_periodic_read
    (W : ℍ ≃ₜ ℍ) (hW : ∀ (d : Deck R.val) (z : ℍ), W (d • z) = Eₐ d • W z)
    (D : T ≃ₜ ℂ) (b : PSLAxis Γ) (t : unitInterval) :
    let H := (liftHomeomorph R.val l).trans (markedOrbitHomeomorph Eₐ W hW)
    (referenceAxisPlaneLoop P l H D b).map t =
      D (oldInPlane P l (π₀ (periodicPulledAxis P ρ W b t.val))) := by
  dsimp only
  let H := (liftHomeomorph R.val l).trans (markedOrbitHomeomorph Eₐ W hW)
  apply congrArg (fun x : Old => D (oldInPlane P l x))
  apply H.injective
  change H (H.symm (projection Γ (b.axis (t.val * b.period)))) =
    projection Γ (W (W.symm (b.axis (t.val * b.period))))
  rw [H.apply_symm_apply,W.apply_symm_apply]

/-- Two physical axes whose reference Jordan disks place every original
finite cusp mark on the same side give words in the same geometric orbit.
The ambient marking, its lift and its oriented action on every peripheral
class are obtained from the common punctured plane. -/
theorem actual_marked_axis_word_orbit_of_matching_reference_shores
    (M : WP.V5.Local.WPSource.GeometricMarkingGroup P)
    (W : ℍ ≃ₜ ℍ) (hW : ∀ (d : Deck R.val) (z : ℍ), W (d • z) = Eₐ d • W z)
    (D : T ≃ₜ ℂ) (a b : PSLAxis Γ)
    (A : DiskBoundedBy (referenceAxisPlaneLoop P l
      ((liftHomeomorph R.val l).trans (markedOrbitHomeomorph Eₐ W hW)) D a))
    (B : DiskBoundedBy (referenceAxisPlaneLoop P l
      ((liftHomeomorph R.val l).trans (markedOrbitHomeomorph Eₐ W hW)) D b))
    (hSide : ∀ i : Fin n, D (labelInPlane P l i) ∈ interior (range A.map) ↔
      D (labelInPlane P l i) ∈ interior (range B.map)) :
    ∃ d : M.geometricAut, pslConjugateOrInverse (d.val ((Eₐ).symm a.deck)) ((Eₐ).symm b.deck) := by
  let H := (liftHomeomorph R.val l).trans (markedOrbitHomeomorph Eₐ W hW)
  let f := referenceAxisPlaneLoop P l H D a
  let g := referenceAxisPlaneLoop P l H D b
  let m (i : Fin n) := D (labelInPlane P l i)
  have hm : Injective m := by
    intro i j he
    have h := congrArg Subtype.val (D.injective he)
    change Sum.inr (e i.castSucc) = Sum.inr (e j.castSucc) at h
    exact Fin.castSucc_injective n ((peripheralCuspClassEquiv R.val l P).injective (Sum.inr.inj h))
  obtain ⟨U,c,K,hK,hId,hMarks,hCurves⟩ :=
    exists_marked_relative_jordan_change A B m hm (referenceAxisPlaneLoop_nonmark P l ρ H D a)
      (referenceAxisPlaneLoop_nonmark P l ρ H D b) hSide
  exact original_reference_geometric_orbit_of_marked_relative_circle_change P l M D
    U hMarks K hK hId ((Eₐ).symm a.deck) ((Eₐ).symm b.deck) (periodicPulledAxis P ρ W a)
    (periodicPulledAxis P ρ W b) (periodicPulledAxis_translates P ρ W hW a)
    (periodicPulledAxis_translates P ρ W hW b) f g
    (referenceAxisPlaneLoop_periodic_read P l ρ W hW D a)
    (referenceAxisPlaneLoop_periodic_read P l ρ W hW D b) c hCurves

end WP.V5.Local.BorderedSource
