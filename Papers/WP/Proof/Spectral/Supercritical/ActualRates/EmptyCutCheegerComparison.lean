import Papers.WP.Proof.Spectral.Supercritical.ActualRates.FullIntrinsicCheegerComparison
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicNativePartition
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicUncutIsometry
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningM1Gap
import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Piece

/-! The original empty finite cut gives the same entire ambient surface
with its exact area, so every internal cut is an original ambient cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.EndpointCuts

open Set MeasureTheory
open WP WP.External WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FermiCollar WP.V5.Local WP.V5.Local.Joint
open WP.Spectral.RelativeGeodesic WP.V5.EndpointWaists
open scoped UpperHalfPlane MatrixGroups ENNReal

universe u v w

private theorem homeomorph_area_image {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [MeasurableSpace Y] [MeasurableSpace Z] [BorelSpace Y] [BorelSpace Z]
    (e : Y ≃ₜ Z) {μ : Measure Y} {ν : Measure Z} (h : MeasurePreserving e μ ν) (S : Set Y) :
    ν (e '' S) = μ S := by
  rw [← h.map_eq, e.measurableEmbedding.map_apply, preimage_image_eq S e.injective]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {g n : ℕ} (X : G.Moduli g n (fun _ => 0))

/-- The uncut source's geometric infimum is bounded by the actual native
internal infimum, with the original primitive bijection and side areas. -/
theorem commonBoundaryCheegerInf_le_nativeInternalInfimum_emptyCut
    (hc : (A.model g n X).surface.domain = univ)
    (l : SL2Lift (sourceDeck (A.model g n X).surface)) (b : ℍ)
    (hb : b ∈ cutOpen l.group ∅) :
    letI : DiscreteTopology l.group := source_lift_discrete (A.model g n X).surface l
    letI : IsCancelSMul l.group ℍ := source_lift_free (A.model g n X).surface l
    commonBoundaryCheegerInf A X ≤ nativeInternalInfimum l.group
      (source_lift_finite_area (A.model g n X).surface hc l) ∅
      (by simp) (by simp) b hb := by
  let B := A.model g n X
  let _ : DiscreteTopology l.group := source_lift_discrete B.surface l
  let _ : IsCancelSMul l.group ℍ := source_lift_free B.surface l
  let hf := source_lift_finite_area B.surface hc l
  let Native := IntrinsicBoundary.intrinsicPiece l.group ∅ b hb hf (by simp) (by simp)
  let R := WP.V5.Stage1.IntrinsicULift.sourcePiece B hc l Native
  let e₀ := (emptyCutIsometry l.group b).toHomeomorph
  let e₁ := (sourceIsometry B.surface hc l).toHomeomorph
  let e : R.model.surface.Point ≃ₜ B.surface.Point :=
    Homeomorph.ulift.trans (e₀.trans e₁)
  have h₀ : MeasurePreserving e₀
      (canonicalArea (pieceGroup l.group ∅ b) (pieceDomain l.group ∅ b))
      (OrbitSurface.area l.group) :=
    emptyCutIsometry_measurePreserving l.group b
  have h₁ : MeasurePreserving e₁ (OrbitSurface.area l.group) B.surface.area :=
    sourceIsometry_area B.surface hc l
  have ha (U : Set R.model.surface.Point) :
      B.surface.area (e '' U) = R.model.surface.area U := by
    have himage : e '' U = e₁ '' (e₀ '' (ULift.down '' U)) := by
      change (fun p : ULift.{u} Native.model.surface.Point => e₁ (e₀ p.down)) '' U = _
      simp only [image_image]
      rfl
    rw [himage, homeomorph_area_image e₁ h₁, homeomorph_area_image e₀ h₀]
    have hu : ULift.up '' (ULift.down '' U) = U := by
      rw [image_image]
      exact image_id U
    have h := WP.V5.Stage1.IntrinsicULift.liftSurface_area_image Native.model.surface
      (ULift.down '' U)
    rw [hu] at h
    exact h.symm
  exact (commonBoundaryCheegerInf_le_fullIntrinsic A R e rfl ha).trans
    (source_piece_internal_infimum_le B hc l Native)

end WP.V5.EndpointCuts
