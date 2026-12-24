import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedRelabelling
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FilledCuspDeckTransport
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! Every permutation of the real peripheral labels has a corresponding
orientation-compatible geometric relabelling of the actual reference. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Filter Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift
open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open WP.Geometry.HyperbolicModel

/-- One filled homeomorphism with an actual fixed germ induces the same
geometric relabelling upstairs and the given projection downstairs. -/
theorem peripheralRelabelling_of_filled_homeomorph
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (σ : Equiv.Perm (Fin n)) (H : FilledPoint l.group ≃ₜ FilledPoint l.group)
    (h : OrbitSurface l.group ≃ₜ OrbitSurface l.group) (x : ℍ)
    (hNear : ∀ᶠ y in nhds (OrbitSurface.projection l.group x), h y = y)
    (hOld : ∀ y, H (oldPoint l.group y) = oldPoint l.group (h y))
    (hCenter : ∀ i, H (newPoint l.group (peripheralCuspClass R.val l P i)) =
      newPoint l.group (peripheralCuspClass R.val l P (σ i))) :
    ∃ r : PeripheralRelabelling P σ,
      ∀ z, OrbitSurface.projection l.group (r.lift z) = h (OrbitSurface.projection l.group z) := by
  obtain ⟨F,e,_,hLocal,hF,hA⟩ := original_SL_quotient_homeomorph_lift_of_local_id l.group h x hNear
  let A := l.equivalence.symm.trans (e.trans l.equivalence)
  let iso := WP.Topology.PlaneIsotopy.isotopicToIdentity_of_eventuallyEq F x hLocal
  have hLabels : ∀ j, pslConjugateOrInverse (P.generator (σ j)) (A (P.generator j)) := by
    intro j
    obtain ⟨d,hd | hd⟩ := lift_transports_filled_cusp_generator l.group l.group H h hOld F e hF hA
      (peripheralPrimitive R.val l P j) (peripheralPrimitive R.val l P (σ j)) (hCenter j)
    · refine ⟨l.equivalence d,Or.inl ?_⟩
      change l.equivalence (e (l.equivalence.symm (P.generator j))) = _
      simpa only [peripheralPrimitive,Subgroup.coe_mk,map_mul,map_inv,peripheralLift_project,
        peripheralLift,MulEquiv.apply_symm_apply] using congrArg l.equivalence hd
    · refine ⟨l.equivalence d,Or.inr ?_⟩
      change l.equivalence (e (l.equivalence.symm (P.generator j))) = _
      simpa only [peripheralPrimitive,Subgroup.coe_mk,map_mul,map_inv,peripheralLift_project,
        peripheralLift,MulEquiv.apply_symm_apply] using congrArg l.equivalence hd
  have hEquiv (a : Deck R.val) (z : ℍ) : F ((a : PSL2) • z) = (A a : PSL2) • F z := by
    let b := l.equivalence.symm a
    have hInput : (a : PSL2) • z = (b : SL(2,ℝ)) • z := by
      simpa only [b,MulEquiv.apply_symm_apply] using lift_action R.val l b z
    change F ((a : PSL2) • z) = (l.equivalence (e b) : PSL2) • F z
    rw [hInput,lift_action R.val l]
    exact hA b z
  exact ⟨⟨A,hLabels,F,iso,hEquiv⟩,hF⟩

/-- Relabel every actual cusp of the fixed complete reference, preserving the
ambient plane orientation and homeomorphism isotopy through a fixed germ. -/
theorem nonempty_peripheralRelabelling {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (σ : Equiv.Perm (Fin n)) :
    Nonempty (PeripheralRelabelling P σ) := by
  obtain ⟨m,hm⟩ := WP.V5.Stage1.CoherentLift.Classical.exists_real_lifting_hom
    (Deck R.val) R.val.property.2
  let l : SL2Lift (Deck R.val) := liftFromHom (Deck R.val) m hm
  let : IsCancelSMul (Deck R.val) ℍ := native_free_of_torsionFree (Deck R.val) R.val.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck R.val) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck R.val) l
  let x := UpperHalfPlane.I
  obtain ⟨H,h,hNear,hOld,hCenter⟩ := exists_reference_filled_homeomorph_permuting_peripheral_labels
    P l σ (OrbitSurface.projection l.group x)
  obtain ⟨r,_⟩ := peripheralRelabelling_of_filled_homeomorph P l σ H h x hNear hOld hCenter
  exact ⟨r⟩

#print axioms peripheralRelabelling_of_filled_homeomorph
#print axioms nonempty_peripheralRelabelling

end WP.V5.BoundaryRelabelProposal
