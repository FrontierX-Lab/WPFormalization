import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSlice
import Papers.WP.Proof.Geometry.ActualClosedSystole

/-! The actual zero-marked slice has a compact complete quotient and
hence the original bounded-length simple systole in every marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.Local.BorderedWP

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCompactCore
open WP.V5.Spectral.ActualCuspCountProof

local instance (Γ : SurfaceGroup) : IsCancelSMul (Deck Γ) ℍ :=
  native_free_of_torsionFree (Deck Γ) Γ.property.2

/-- The original complete marked slice with no prescribed ends has
an actual shortest simple geodesic, with a bound from its physical area. -/
theorem exists_actual_closed_zero_slice_systole
    {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val 0}
    (ρ : MarkedRepresentation P (fun _ => 0)) (l : SL2Lift (Deck (markedImage ρ))) :
    letI := lift_discrete (Deck (markedImage ρ)) l
    letI := lift_free (Deck (markedImage ρ)) l
    ∃ u : PrimitiveAxis (DeckGroup l.group) univ,
      u.period <
        2 * Real.arcosh (2 + (OrbitSurface.area l.group univ).toReal / (2 * Real.pi)) ∧
      (∀ γ : l.group, γ ≠ 1 → u.period ≤ Axial.translationLength γ) ∧
      InjOn (OrbitSurface.projection l.group ∘ u.axis) (Ico 0 u.period) := by
  let Γ := markedImage ρ
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  have hCofin : IsCofinite Γ :=
    ((actual_zero_mixedAdmissible_iff P ρ.val).mp ρ.property).cofinite
  have hArea : OrbitSurface.area l.group univ = area Γ univ := by
    simpa using (WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving Γ l).measure_preimage
      (s := univ) MeasurableSet.univ.nullMeasurableSet
  have hf : OrbitSurface.area l.group univ ≠ ⊤ := hArea.trans_ne hCofin.2
  have hNo (γ : l.group) (hγ : γ ≠ 1) : |Matrix.trace (γ : SL(2, ℝ)).val| ≠ 2 := by
    intro h
    have hPar := (lift_parabolic_iff_trace Γ l γ hγ).mpr h
    obtain ⟨b,hb⟩ := ρ.val.hom.rangeRestrict_surjective (l.equivalence γ)
    have hρ : ρ.val.hom b = (l.equivalence γ : PSL2) := congrArg Subtype.val hb
    obtain ⟨i,_⟩ := (ρ.property.cusps b).mp (hρ ▸ hPar)
    exact Fin.elim0 i
  have hThin : parabolicThinPart l.group (1 / 4) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro p ⟨z,hz,γ,hγ,hTrace,hDisp⟩
    exact hNo γ hγ hTrace
  have hCompact := isCompact_parabolicTruncation l.group hf
  rw [parabolicTruncation, hThin, compl_empty] at hCompact
  exact ActualSurface.exists_actual_closed_systole_of_finite_area l.group hf hCompact

end WP.V5.Local.BorderedWP
