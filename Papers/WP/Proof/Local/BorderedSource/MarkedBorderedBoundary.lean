import Papers.WP.Proof.Local.BorderedSource.OneCuffCoreInvariance
import Papers.WP.Proof.Local.BorderedSource.NativeFamily
import Papers.WP.Proof.Local.CoreEndsDictionary.BoundaryLabels
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Simplicity
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.Geometry
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility

/-! Realization of all marked boundary circles by their own projected primitive axes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreCover
open WP.V5.Local.CoreMarking WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Stage1 WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicModel.ConvexDomain

universe u v

variable {Γ : SurfaceGroup} {m : ℕ} {D : BorderedGeometry.{u, v}}

/-- A boundary labelling of the marked core determines simple disjoint curves on the
physical surface, covering its whole intrinsic boundary. -/
theorem marked_boundary_realization (C : CoreCoordinateRealization D.surface Γ)
    (l : SL2Lift (Deck Γ)) (hgeo : LocallyGeodesicBoundary (coreDomain (Deck Γ)))
    (β : BoundarySystem Γ m) (e : Fin D.boundaries ≃ Fin m) :
    ∃ R : BoundaryRealization D, ∀ i, R.curve i =
      D.curves.classOf (C.markedAxisEquiv (β.axis (e i))) := by
  let γ := fun i => D.curves.classOf (C.markedAxisEquiv (β.axis (e i)))
  have tr (i) : D.curves.trace (γ i) = C.point '' range (markedAxisCorePoint (β.axis (e i))) :=
    (C.marked_axis_class_length_trace D.curves (β.axis (e i))).2
  have hsimple (i) : SimpleTrace D (γ i) := by
    let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
    let := CoherentLift.lift_discrete (Deck Γ) l
    let := CoherentLift.lift_free (Deck Γ) l
    let a := β.axis (e i)
    apply (C.marked_axis_class_simple_iff (B := D) a).mpr
    apply (hasSimpleWaistTrace_iff_proj_injective Γ _ a.deck.property a.axis a.isometry
      a.period a.period_pos a.translates).mpr
    have hinj := CompactCoreBoundary.boundary_axis_injOn l.group (coreDomain (Deck Γ))
      (FGCore.core_invariant (Deck Γ) l) hgeo (axisToNative Γ l a) (β.frontier (e i))
    intro s hs t ht he
    exact hinj hs ht ((liftForward_bijective Γ l).injective he)
  have hdisj (i j) (hij : i ≠ j) :
      Disjoint (D.curves.trace (γ i)) (D.curves.trace (γ j)) := by
    rw [tr, tr]
    apply Set.disjoint_left.mpr
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ ⟨_, ⟨t, rfl⟩, he⟩
    let p : CoreBoundary Γ := ⟨projection Γ ((β.axis (e i)).axis s),
      _, β.frontier _ (mem_range_self s), rfl⟩
    have hi : p.val ∈ pslAxisTrace Γ (β.axis (e i)) := ⟨_, ⟨s, rfl⟩, rfl⟩
    have hj : p.val ∈ pslAxisTrace Γ (β.axis (e j)) :=
      ⟨_, ⟨t, rfl⟩, congrArg Subtype.val (C.point.injective he)⟩
    exact hij (e.injective (β.components.injective
      (((β.trace_component _ p).mp hi).symm.trans ((β.trace_component _ p).mp hj))))
  have hinj : Function.Injective γ := by
    intro i j he
    by_contra h
    have hx : (D.curves.trace (γ i)).Nonempty := by
      rw [tr]
      exact (range_nonempty _).image _
    obtain ⟨x, hx⟩ := hx
    exact Set.disjoint_left.mp (hdisj i j h) hx (he ▸ hx)
  refine ⟨⟨γ, hinj, hsimple, hdisj, ?_⟩, fun _ => rfl⟩
  rw [← C.image_marked_core_boundary (B := D)]
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    rw [tr i] at hi
    obtain ⟨_, ⟨t, rfl⟩, rfl⟩ := hi
    exact ⟨_, ⟨_, β.frontier _ (mem_range_self t), rfl⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, _, ⟨t, rfl⟩, he⟩ := β.trace_cover ⟨p.val, hp⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    apply mem_iUnion.mpr
    refine ⟨j, ?_⟩
    rw [tr]
    exact ⟨_, ⟨t, rfl⟩, congrArg C.point (Subtype.ext he)⟩

/-- The representative chosen by the unmarked physical curve system differs from
the labelled primitive only by deck conjugacy and possibly inversion. -/
theorem marked_axis_same_boundary_deck (C : CoreCoordinateRealization D.surface Γ)
    (a : PSLAxis Γ) (p : PSL2) (h : ∃ b : Deck Γ,
      (a.deck : PSL2) = (b : PSL2) * p * (b : PSL2)⁻¹ ∨
      (a.deck : PSL2) = (b : PSL2) * p⁻¹ * (b : PSL2)⁻¹) :
    SameBoundaryDeckClass D.surface
      ((D.curves.representative (D.curves.classOf (C.markedAxisEquiv a))).deck : DeckIsometry)
      (C.coordinate * p * C.coordinate⁻¹) := by
  obtain ⟨b, hb⟩ := h
  let q := C.coordinate * (b : PSL2) * C.coordinate⁻¹
  have hq : pslToIsometryHom q ∈ D.surface.Γ := by
    rw [C.group_eq]
    exact ⟨q, ⟨_, b.property, rfl⟩, rfl⟩
  let d : D.surface.Γ := ⟨_, hq⟩
  let c := C.markedAxisEquiv a
  have hc : (c.deck : DeckIsometry) =
      pslToIsometryHom (C.coordinate * (a.deck : PSL2) * C.coordinate⁻¹) := rfl
  obtain ⟨u, hu⟩ := (D.curves.class_eq_iff c _).mp
    (D.curves.class_representative (D.curves.classOf c)).symm
  refine ⟨u * d, ?_⟩
  change ((D.curves.representative (D.curves.classOf c)).deck : DeckIsometry) = _ ∨
    ((D.curves.representative (D.curves.classOf c)).deck : DeckIsometry) = _
  rcases hu with hu | hu <;> rcases hb with hb | hb
  · left
    simp only [hu, Subgroup.coe_mul, Subgroup.coe_inv, hc, hb, d, q, map_mul, map_inv]
    group
  · right
    simp only [hu, Subgroup.coe_mul, Subgroup.coe_inv, hc, hb, d, q, map_mul, map_inv]
    group
  · right
    simp only [hu, Subgroup.coe_mul, Subgroup.coe_inv, hc, hb, d, q, map_mul, map_inv]
    group
  · left
    simp only [hu, Subgroup.coe_mul, Subgroup.coe_inv, hc, hb, d, q, map_mul, map_inv]
    group

end WP.V5.Local.BorderedSource
