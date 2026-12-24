import Papers.WP.Proof.Local.NativeCoreDeck.FiniteCut
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete
import Papers.WP.Proof.Local.FiberLocalization.Quotient
import Papers.WP.Proof.Geometry.QuotientTubeDistance

/-! The exact finite-cut group supplies its own effective coherent lift.
The pullback of the original PSL tube is the metric tube in that same
complete SL quotient. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.IntrinsicFiber

open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FiberLocalization
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.ConvexDomain

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)
  (Γ : Representation.SurfaceGroup)
  (hGroup : sourceDeck (finiteCutQuotientSurface Δ hf F hs hd z hz) = Γ.val.group)

local notation "K" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "S" => finiteCutQuotientSurface Δ hf F hs hd z hz

/-- The original free finite-cut subgroup is itself a coherent lift of its true
effective deck group. Its projection equivalence requires no existence assumption. -/
def finiteCutCoherentLift : SL2Lift (Representation.Deck Γ) := by
  let π := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
  have hAction (b : K) : pslToIsometryHom (π (b : SL(2, ℝ))) = deckAction K b := by
    apply IsometryEquiv.ext
    intro u
    rfl
  have hMem (b : K) : π (b : SL(2, ℝ)) ∈ Representation.Deck Γ := by
    change π (b : SL(2, ℝ)) ∈ Γ.val.group
    rw [← hGroup]
    change pslToIsometryHom (π (b : SL(2, ℝ))) ∈ (S).Γ
    exact ⟨b, (hAction b).symm⟩
  let p : K →* Representation.Deck Γ := (π.comp (K).subtype).codRestrict _ hMem
  have hi : Function.Injective p := by
    intro b c he
    have hVal := congrArg Subtype.val he
    have hAt := congrArg (fun a : PSL2 => a • UpperHalfPlane.I) hVal
    change b • UpperHalfPlane.I = c • UpperHalfPlane.I at hAt
    exact IsCancelSMul.right_cancel b c UpperHalfPlane.I hAt
  have hsurj : Function.Surjective p := by
    intro a
    have hMemA : (a : PSL2) ∈ sourceDeck S := hGroup.symm ▸ a.property
    change pslToIsometryHom (a : PSL2) ∈ DeckGroup K at hMemA
    obtain ⟨b, hb⟩ := hMemA
    refine ⟨b, Subtype.ext (pslToIsometryHom_injective ?_)⟩
    exact (hAction b).trans hb
  exact ⟨K, MulEquiv.ofBijective p ⟨hi, hsurj⟩, fun _ => rfl⟩

/-- The true cut core has precisely its area as a measurable part of the same
complete orbit surface. -/
theorem finite_cut_native_core_area :
    (S).area univ = OrbitSurface.area K (imageDomain K C) := by
  rw [finiteCutQuotientSurface_area]
  exact canonicalArea_univ K C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)

/-- The actual area of the closed PSL core neighborhood equals the area of
the same metric sublevel in the corresponding complete SL quotient. -/
theorem finite_cut_neighborhood_area_transfer (r : ℝ) :
    Representation.area Γ (coreNeighborhood Γ (S).domain (source_core_invariant S Γ hGroup) r) =
      OrbitSurface.area K {p | infDist p (imageDomain K C) ≤ r} := by
  let l := finiteCutCoherentLift Δ hf F hs hd z hz Γ hGroup
  let E := WP.V5.Task2.CriticalMoving.Joint.liftForward Γ l
  let U := coreNeighborhood Γ (S).domain (source_core_invariant S Γ hGroup) r
  have hM := WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving Γ l
  have hMeas : MeasurableSet U := measurableSet_coreNeighborhood _ _ _ _
  have hpre : E ⁻¹' U = {p : OrbitSurface K | infDist p (imageDomain K C) ≤ r} := by
    ext p
    obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective K p
    change infDist x C ≤ r ↔ infDist (OrbitSurface.projection K x) (OrbitSurface.projection K '' C) ≤ r
    rw [OrbitSurface.infDist_projection_image_eq K C
      ⟨z, subset_closure (mem_cutComponent Δ F z hz)⟩ (pieceDomain_invariant Δ F z)]
  have h := hM.measure_preimage hMeas.nullMeasurableSet
  change OrbitSurface.area K (E ⁻¹' U) = Representation.area Γ U at h
  exact (hpre ▸ h).symm

end WP.V5.Local.IntrinsicFiber
