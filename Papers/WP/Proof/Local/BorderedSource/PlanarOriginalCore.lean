import Papers.WP.Proof.Local.BorderedSource.ReferenceCuspCoordinates
import Papers.WP.Proof.Local.WeilPetersson.Classical.FrickeCoreCalibration
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Actual
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Factories
import Papers.WP.Proof.Geometry.ActualRelativeExteriorConsequences.NativeCardinality
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.PeripheralCuspClassEquivalence
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility

/-! The genus of the original one-positive-boundary core, computed with
the exact existing labelled Fricke normalization and its own boundary. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2050000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal Classical

namespace WP.V5.Local.BorderedSource

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.Joint WP.V5.Local.CoreCover WP.V5.Local.CoreMarking
open WP.V5.Stage1 WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Spectral (carrierBoundaryLengths)
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.ExteriorConsequences (connectedComponentsEquiv)

universe u v w

private theorem positive_single_cuff_card (k : ℕ) (x : Fin 1 → ℝ) (hx : ∀ i, 0 < x i) :
    Fintype.card {i : Fin (k+1) // 0 < carrierBoundaryLengths k x i} = 1 := by
  let I := {i : Fin (k+1) // 0 < carrierBoundaryLengths k x i}
  have h (j : Fin (k+1)) (hj : 0 < carrierBoundaryLengths k x j) : j = Fin.natAdd k 0 := by
    revert hj
    refine Fin.addCases ?_ ?_ j
    · intro i hi
      simp [carrierBoundaryLengths] at hi
    · intro i _
      rw [Subsingleton.elim i (0 : Fin 1)]
  let b : I := ⟨Fin.natAdd k 0,by simpa only [carrierBoundaryLengths,Fin.append_right] using hx 0⟩
  let : Unique I := ⟨⟨b⟩,fun j => Subtype.ext (h j.val j.property)⟩
  exact Fintype.card_unique

/-- The actual closed parent from the finite seam cuts has zero genus,
(k) original cusp classes and one actual geodesic boundary circle.
Only the already registered normal Fricke/core calibration is used. -/
theorem planar_marked_core_model_exact
    {Ppsi : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc}
    {k : ℕ} {hk : WP.Stable 0 (k+1)} (S : ClassicalWPTypeSource B 0 (k+1) hk)
    (x : Fin 1 → ℝ) (hx : ∀ i, 0 < x i)
    (ρ : BorderedWP.MarkedRepresentation S.referencePeripheral (carrierBoundaryLengths k x))
    (l : SL2Lift (Deck (BorderedWP.markedImage ρ))) :
    let Γ := BorderedWP.markedImage ρ
    let K := coreDomain Γ.val.group
    letI := CoherentLift.lift_discrete (Deck Γ) l
    letI := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
    letI := CoherentLift.lift_free (Deck Γ) l
    ∃ (o : ℍ) (ho : o ∈ interior K)
      (hg : LocallyGeodesicBoundary K) (hF : IsCompact (boundary l.group K))
      (hArea : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group (imageDomain l.group K) ≠ ⊤),
      let D := CoreDoubleSeam.borderedGeometry l.group K (FGCore.core_invariant Γ.val.group l)
        (coreDomain_closed Γ.val.group) (coreDomain_convex Γ.val.group) hg o ho hF hArea
      D.genus = 0 ∧ D.cusps = k ∧ D.boundaries = 1 := by
  dsimp only
  let Γ := BorderedWP.markedImage ρ
  let K := coreDomain Γ.val.group
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := CoherentLift.lift_discrete (Deck Γ) l
  let := CoherentLift.lift_free (Deck Γ) l
  obtain ⟨hfg,hnc,hFricke⟩ :=
    WP.V5.Local.WeilPetersson.Classical.labelled_fricke_core_metric S (carrierBoundaryLengths k x) ρ
  obtain ⟨⟨o,ho⟩,hg,hA,hProjected⟩ :=
    StrongFGCore.Classical.finitelyGenerated_core_geometry Γ.val.group l hfg hnc
  let hi := FGCore.core_invariant Γ.val.group l
  let hclosed := coreDomain_closed Γ.val.group
  let hconv := coreDomain_convex Γ.val.group
  have hF : IsCompact (boundary l.group K) :=
    CompactCoreBoundary.boundary_compact_of_projected_frontier l.group K hi hclosed hProjected
  let D := CoreDoubleSeam.borderedGeometry l.group K hi hclosed hconv hg o ho hF hA
  obtain ⟨hReal,Beta,_,_⟩ := hFricke l
  have hArea : (D.surface.area univ).toReal = 2 * Real.pi * ((k : ℝ)-1) := by
    rw [CoreDoubleSeam.borderedGeometry_surface l.group K hi hclosed hconv hg o ho hF hA]
    change (canonicalArea l.group K univ).toReal = _
    change (canonicalArea l.group K univ).toReal = _ at hReal
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,zero_add] using
      (hReal.trans (by push_cast; ring))
  have hCusp : D.cusps = k :=
    (CoreDoubleSeam.borderedGeometry_cusps l.group K hi hclosed hconv hg o ho hF hA).trans
      (actual_cuspClass_card Γ l (markedCuspPeripherals hx ρ))
  let e := liftHomeomorph Γ l
  have hImage : e '' frontier (imageDomain l.group K) = projection Γ '' frontier K := by
    rw [←CompactCoreBoundary.projected_frontier_eq l.group K hi,image_image]
    rfl
  let eB : boundary l.group K ≃ₜ CoreBoundary Γ :=
    (boundaryAmbientHomeomorph l.group K hi hclosed).trans
      ((e.image (frontier (imageDomain l.group K))).trans (Homeomorph.setCongr hImage))
  have hB : D.boundaries = 1 := by
    rw [CoreDoubleSeam.borderedGeometry_boundaries l.group K hi hclosed hconv hg o ho hF hA,
      Nat.card_congr (connectedComponentsEquiv eB), ←Nat.card_congr Beta.componentIndex, Nat.card_fin]
    exact positive_single_cuff_card k x hx
  have hEuler : (D.negativeEuler : ℝ) + 2 =
      2*(D.genus : ℝ)+(D.cusps : ℝ)+(D.boundaries : ℝ) := by exact_mod_cast D.euler_eq
  rw [hCusp,hB] at hEuler
  norm_num at hEuler
  rw [D.gauss_bonnet,ENNReal.toReal_ofReal (by positivity)] at hArea
  have hNeg := mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0) hArea
  have hzero : (D.genus : ℝ) = 0 := by linarith only [hNeg,hEuler]
  exact ⟨o,ho,hg,hF,hA,by exact_mod_cast hzero,hCusp,hB⟩

end WP.V5.Local.BorderedSource
