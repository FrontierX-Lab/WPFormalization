import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualClosedCutMaskRefinement
import Papers.WP.Proof.Local.BorderedSource.CoreCoordinates

/-! Measure transport between the literal coarse-cut cap and a second model
on the same marked core. The original ambient mask is retained by transport. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory

universe u

/-- The actual native cap point carries the restricted ambient area of
the same closed original cut piece under the common marked core. -/
theorem actual_same_marked_core_cap_ambient_measurePreserving
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (C : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ C, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ C) {Γ : SurfaceGroup} {Q : QuotientSurface.{u}}
    (Ccut : CoreCoordinateRealization (finiteCutQuotientSurface Δ hf C hs hd z hz) Γ)
    (Ccap : CoreCoordinateRealization Q Γ) :
    MeasurePreserving (closedPieceAmbientMap Δ C z ∘ (Ccut.point ∘ Ccap.point.symm))
      Q.area ((OrbitSurface.area Δ).restrict (ambientComponentImage Δ C z)) := by
  have hTop (h : QuotientGeometrySpecification Γ) :
      (inferInstance : TopologicalSpace (OrbitSurface Γ)) =
        (metricSpaceFromSpecification Γ h).toUniformSpace.toTopologicalSpace := by
    rcases h with ⟨hsym,htri,hsep,htop,_,_,_,_⟩
    rfl
  let _ : MetricSpace (OrbitSurface Γ) :=
    (metricSpaceFromSpecification Γ Ccap.geometry).replaceTopology (hTop Ccap.geometry)
  let I : CorePoint Γ ≃ᵢ Q.Point := ⟨Ccap.point,Ccap.point_isometry⟩
  let E := I.toHomeomorph.toMeasurableEquiv
  have hE : MeasurePreserving E (coreArea Γ) Q.area := Ccap.area_preserving
  have hTransport : MeasurePreserving (Ccut.point ∘ Ccap.point.symm) Q.area
      (finiteCutQuotientSurface Δ hf C hs hd z hz).area :=
    Ccut.area_preserving.comp (MeasurePreserving.symm E hE)
  exact (actual_closed_cut_measurePreserving Δ C z hz).comp hTransport

/-- When the two models carry the same physical marked core, the cap's
area on the inherited mask is the sum over its actual fine chambers.
This applies to the original WP-valued cap once its marked coordinate
is read from the actual cut point. -/
theorem actual_same_marked_core_cap_mask_area_eq_refinement
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (C F : Finset (Classes.Primitive Δ)) (hCF : C ⊆ F)
    (hs : ∀ c ∈ C, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ C) {Γ : SurfaceGroup} {Q : QuotientSurface.{u}}
    (Ccut : CoreCoordinateRealization (finiteCutQuotientSurface Δ hf C hs hd z hz) Γ)
    (Ccap : CoreCoordinateRealization Q Γ)
    (K : Set (OrbitSurface Δ)) (hK : MeasurableSet K) (hAvoid : K ⊆ (cutTrace Δ F)ᶜ)
    {n : ℕ} (e : Components Δ F ≃ Fin n) :
    let nativeToAmbient := closedPieceAmbientMap Δ C z ∘ (Ccut.point ∘ Ccap.point.symm)
    Q.area (nativeToAmbient ⁻¹' K) =
      ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i =>
        OrbitSurface.projection Δ (lift Δ F (e.symm i)) ∈ ambientComponentImage Δ C z),
        canonicalArea (pieceGroup Δ F (lift Δ F (e.symm i)))
          (pieceDomain Δ F (lift Δ F (e.symm i)))
          ((closedPieceAmbientMap Δ F (lift Δ F (e.symm i))) ⁻¹' K) := by
  have hTransport := actual_same_marked_core_cap_ambient_measurePreserving Δ hf C hs hd z hz Ccut Ccap
  change Q.area ((closedPieceAmbientMap Δ C z ∘ (Ccut.point ∘ Ccap.point.symm)) ⁻¹' K) = _
  rw [hTransport.measure_preimage hK.nullMeasurableSet,
    ←(actual_closed_cut_measurePreserving Δ C z hz).measure_preimage hK.nullMeasurableSet]
  exact actual_closed_cut_area_eq_sum_refined_mask Δ C F hCF z hz K hK hAvoid e

end WP.V5.Local.BorderedSource
