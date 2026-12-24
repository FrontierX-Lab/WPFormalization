import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualLevelQuotient
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualRegularLevelTimeCharts
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualLevelOneComponent
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularLeafComponentTopology

/-! Compact relative level classification on the original finite cut. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups ContDiff Manifold

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge FiniteCut

private lemma eventually_time_translate_iff
    {M : Type*} [AddAction ℝ M] (K : Set M) (x : M) (t : ℝ) :
    (∀ᶠ s in 𝓝 (0 : ℝ), s +ᵥ (t +ᵥ x) ∈ K) ↔
      ∀ᶠ s in 𝓝 t, s +ᵥ x ∈ K := by
  constructor
  · intro h
    have ht : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℝ => s - t) t :=
        (continuous_id.sub continuous_const).continuousAt
      change Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 (t - t)) at hc
      rwa [sub_self] at hc
    filter_upwards [ht h] with s hs
    change (s - t) +ᵥ (t +ᵥ x) ∈ K at hs
    rwa [← add_vadd, sub_add_cancel] at hs
  · intro h
    have ht : Tendsto (fun s : ℝ => s + t) (𝓝 0) (𝓝 t) := by
      have hc : ContinuousAt (fun s : ℝ => s + t) 0 :=
        (continuous_id.add continuous_const).continuousAt
      change Tendsto (fun s : ℝ => s + t) (𝓝 0) (𝓝 (0 + t)) at hc
      rwa [zero_add] at hc
    filter_upwards [ht h] with s hs
    change (s + t) +ᵥ x ∈ K at hs
    rwa [add_vadd] at hs

/-- The original compact regular relative level consists of a finite
disjoint collection of smooth circles and transverse proper arcs. -/
theorem finiteCut_compactRegularRelativeLevelComponents_actual
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    WP.External.Classical.CompactRegularRelativeLevelComponents Δ hf F hs hd z hz := by
  intro u φ r hφ hRead hReg hCompact
  let Γ := pieceGroup Δ F z
  let C := pieceDomain Δ F z
  let X := Space Γ C
  let L : Set X := {x | u x = r}
  let K : Set (OrbitSurface Γ) := Subtype.val '' L
  obtain ⟨hInv, hc, hConv, ⟨o, ho⟩, hGeo, _⟩ := pieceDomain_geometry Δ F hs hd z hz
  have hClosure : closure (interior C) = C := pieceDomain_closure_interior Δ F z hz
  have hLift (w : C) : φ (w.val : ℂ) = u (restrictedProjection Γ C w) := by
    refine (hRead w.val w.property).trans ?_
    apply congrArg u
    apply Subtype.ext
    exact finiteCutQuotientSurface_project_value Δ hf F hs hd z hz w.val w.property
  let : LocallyConnectedSpace L :=
    locallyConnectedSpace_actual_quotient_regular_level Γ C o hInv hc hConv ho hGeo
      u φ r hφ hReg hLift
  let : CompactSpace L := isCompact_iff_compactSpace.mp hCompact
  obtain ⟨f, W, V, A, hF, hW, hKW, hFW, hV, hVN, hA, hCons, hD⟩ :=
    exists_originalAmbientRegularLevelFlow Γ C hInv hClosure u φ r hφ hLift hReg hCompact
  let := A
  obtain ⟨hNear, hGood, hChart⟩ :=
    actualRegularLevelTimeCharts Γ C hInv hc hConv o ho hGeo u φ r hReg hLift
      f W hF hW hKW hFW hD V hV hVN A hA hCons
  apply exists_finite_original_level_family_of_component_records (Γ := Γ) (C := C) L
  intro i
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
  let D := relativeLevelComponentCarrier L (ConnectedComponents.mk x)
  let q := x.val.val
  have hq : q ∈ K := mem_image_of_mem _ x.property
  have hDComp : (Subtype.val : X → OrbitSurface Γ) '' D = connectedComponentIn K q :=
    ambientRelativeLevelComponentCarrier_eq_connectedComponentIn L x
  have hqD : q ∈ (Subtype.val : X → OrbitSurface Γ) '' D :=
    hDComp.symm ▸ mem_connectedComponentIn hq
  obtain ⟨hSub, hComp, hConn, hClopen⟩ :=
    ambientRelativeLevelComponentCarrier_properties L hCompact (ConnectedComponents.mk x)
  obtain ⟨e, J, he, hJ, heK⟩ := hChart ⟨q, hq⟩
  have hOther := exists_ne_of_relatively_open_level_slice K
    ((Subtype.val : X → OrbitSurface Γ) '' D) hSub hClopen.isOpen q hqD e he r J hJ heK
  have hCont (y : OrbitSurface Γ) : Continuous (fun t : ℝ => t +ᵥ y) := (hA y).continuous
  have hOpen : ∀ y ∈ (Subtype.val : X → OrbitSurface Γ) '' D,
      IsOpenMap (flowTimeComponentMap ((Subtype.val : X → OrbitSurface Γ) '' D) y) := by
    rw [hDComp]
    intro y _
    exact isOpenMap_flowTimeComponentMap_on_connectedComponentIn K q hq
      (fun x _ => hCont x) hNear y
  have hTimes : flowTimeComponent ((Subtype.val : X → OrbitSurface Γ) '' D) q =
      flowTimeComponent K q := by
    rw [hDComp, flowTimeComponent_connectedComponentIn_eq K q hq (hCont q)]
  apply original_relative_level_component_of_flow Γ C D hComp hConn.isPreconnected q hqD
    hOther (hCont q) hOpen
  intro t ht
  have htK : t ∈ flowTimeComponent K q := hTimes ▸ ht
  have hp : t +ᵥ q ∈ K := mem_leaf_of_mem_flowTimeComponent htK
  obtain ⟨hI, hT, hR⟩ := hGood q t hp
  refine ⟨hR, ?_, hT⟩
  rw [hTimes]
  exact hI.trans (eventually_time_translate_iff K q t).symm |>.trans
    (mem_interior_flowTimeComponent_iff K q t htK).symm

end WP.Spectral.RelativeGeodesic
