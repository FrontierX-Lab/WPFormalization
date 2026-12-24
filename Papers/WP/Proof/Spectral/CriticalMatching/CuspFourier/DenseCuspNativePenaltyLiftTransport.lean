import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspCoherentChamberCusps
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativeRegionGeometry
import Papers.WP.Proof.Local.CoreSL.TraceCut
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Simple

/-! The original geodesic penalty is unchanged when the same WP source is
read in another coherent SL lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology Classical

namespace WP.V5.Stage1.DenseCuspZero

open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.PrimitiveTransport

universe u v
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l₁ l₂ : SL2Lift (sourceDeck B.surface))
local instance nativePenaltyTransportDiscrete₁ : DiscreteTopology l₁.group := source_lift_discrete B.surface l₁
local instance nativePenaltyTransportFree₁ : IsCancelSMul l₁.group ℍ := source_lift_free B.surface l₁
local instance nativePenaltyTransportDiscrete₂ : DiscreteTopology l₂.group := source_lift_discrete B.surface l₂
local instance nativePenaltyTransportFree₂ : IsCancelSMul l₂.group ℍ := source_lift_free B.surface l₂

private theorem cutClasses_eq_ordered_window {r : ℕ} (γ : Fin r → B.curves.Primitive)
    (l : SL2Lift (sourceDeck B.surface)) :
    cutClasses B.surface hc B.curves l (Finset.univ.image γ) =
      orderedCut l.group (fun i => primitiveEquiv B.surface hc B.curves l (γ i)) := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  · intro ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_map.mpr ⟨γ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩

include hc in
/-- The same connected geodesic competitor in two coherent realizations of
one original surface has exactly the same penalty, rank and actual cusps. -/
theorem native_penalty_region_transport (R : NativePenaltyRegion l₁.group) :
    ∃ R' : NativePenaltyRegion l₂.group, R'.rank = R.rank ∧ R'.cusps = R.cusps ∧
      ∀ β, R'.ratio β = R.ratio β := by
  classical
  let E₁ := primitiveEquiv B.surface hc B.curves l₁
  let E₂ := primitiveEquiv B.surface hc B.curves l₂
  let γ (i : Fin R.rank) := E₁.symm (R.waist i)
  let κ (i : Fin R.rank) := E₂ (γ i)
  have hγ (i : Fin R.rank) : E₁ (γ i) = R.waist i := E₁.apply_symm_apply _
  have hi : Function.Injective κ := E₂.injective.comp (E₁.symm.injective.comp R.injective)
  have hs (i : Fin R.rank) : InjOn
      (OrbitSurface.projection l₂.group ∘ (Classes.representative l₂.group (κ i)).axis)
      (Ico 0 (Classes.length l₂.group (κ i))) := by
    apply (primitiveEquiv_simpleTrace_iff B hc l₂ (γ i)).mp
    apply (primitiveEquiv_simpleTrace_iff B hc l₁ (γ i)).mpr
    change InjOn (OrbitSurface.projection l₁.group ∘ (Classes.representative l₁.group (E₁ (γ i))).axis)
      (Ico 0 (Classes.length l₁.group (E₁ (γ i))))
    rw [hγ i]
    exact R.simple i
  have hd (i j : Fin R.rank) (h : i ≠ j) :
      Disjoint (Classes.trace l₂.group (κ i)) (Classes.trace l₂.group (κ j)) := by
    apply (primitiveEquiv_disjoint_iff B.surface hc B.curves l₂ _ _).mpr
    apply (primitiveEquiv_disjoint_iff B.surface hc B.curves l₁ (γ i) (γ j)).mp
    change Disjoint (Classes.trace l₁.group (E₁ (γ i))) (Classes.trace l₁.group (E₁ (γ j)))
    rw [hγ i, hγ j]
    exact R.disjoint i j h
  let F₁ := orderedCut l₁.group R.waist
  let F₂ := orderedCut l₂.group κ
  let S := Finset.univ.image γ
  have hF₁ : cutClasses B.surface hc B.curves l₁ S = F₁ := by
    have h := cutClasses_eq_ordered_window B hc γ l₁
    have hEq : (fun i => E₁ (γ i)) = R.waist := funext hγ
    exact h.trans (congrArg (orderedCut l₁.group) hEq)
  have hF₂ : cutClasses B.surface hc B.curves l₂ S = F₂ := cutClasses_eq_ordered_window B hc γ l₂
  have hOpen : cutOpen l₁.group F₁ = cutOpen l₂.group F₂ := by
    rw [← hF₁, ← hF₂, WP.V5.Local.CoreSL.cutOpen_eq, WP.V5.Local.CoreSL.cutOpen_eq]
  let z := GlobalFactory.lift l₁.group F₁ R.centre
  have hz₁ : z ∈ cutOpen l₁.group F₁ := GlobalFactory.lift_mem l₁.group F₁ R.centre
  have hz₂ : z ∈ cutOpen l₂.group F₂ := hOpen ▸ hz₁
  let v := factoryVertex l₂.group F₂ z hz₂
  let K₁ := componentImage l₁.group F₁ R.centre
  let K₂ := componentImage l₂.group F₂ v
  have hCut : cutComponent l₁.group F₁ z = cutComponent l₂.group F₂ z := by
    unfold cutComponent
    rw [hOpen]
  let q₁ := sourceIsometry B.surface hc l₁
  let q₂ := sourceIsometry B.surface hc l₂
  let q := q₁.trans q₂.symm
  have hπ (x : ℍ) : q (OrbitSurface.projection l₁.group x) = OrbitSurface.projection l₂.group x := by
    apply q₂.injective
    change q₂ (q₂.symm (q₁ (OrbitSurface.projection l₁.group x))) = _
    rw [IsometryEquiv.apply_symm_apply]
    exact (CoherentLift.sourceIsometry_projection B.surface hc l₁ x).trans
      (CoherentLift.sourceIsometry_projection B.surface hc l₂ x).symm
  have hImage : q '' K₁ = K₂ := by
    rw [show K₂ = ambientComponentImage l₂.group F₂ z from (factory_image_eq l₂.group F₂ z hz₂).symm]
    change q '' (OrbitSurface.projection l₁.group '' cutComponent l₁.group F₁ z) =
      OrbitSurface.projection l₂.group '' cutComponent l₂.group F₂ z
    rw [image_image, hCut]
    exact congrArg (fun f => f '' cutComponent l₂.group F₂ z) (funext hπ)
  let Y := closure K₂
  have hYY : q '' R.region = Y := by
    calc
      _ = closure (q '' K₁) := q.toHomeomorph.image_closure K₁
      _ = _ := congrArg closure hImage
  have hOld := NativePenaltyRegion.interior_frontier l₁.group R
  have hInt : interior Y = K₂ := by
    have hh := q.toHomeomorph.image_interior R.region
    change q '' interior R.region = interior (q '' R.region) at hh
    rw [hOld.1, hImage, hYY] at hh
    exact hh.symm
  have hFront : frontier Y = cutTrace l₂.group F₂ := by
    have hF := q.toHomeomorph.image_frontier R.region
    change q '' frontier R.region = frontier (q '' R.region) at hF
    rw [← hYY, ← hF, hOld.2]
    ext p
    obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective l₂.group p
    have hOldMem : OrbitSurface.projection l₁.group x ∈ cutTrace l₁.group F₁ ↔
        OrbitSurface.projection l₂.group x ∈ cutTrace l₂.group F₂ := by
      have hUp : OrbitSurface.projection l₁.group ⁻¹' cutTrace l₁.group F₁ =
          OrbitSurface.projection l₂.group ⁻¹' cutTrace l₂.group F₂ := by
        simpa only [cutOpen, compl_compl, upstairsCut] using congrArg compl hOpen
      exact Set.ext_iff.mp hUp x
    constructor
    · rintro ⟨p, hp, he⟩
      have hp' := q.injective (he.trans (hπ x).symm)
      exact hOldMem.mp (hp' ▸ hp)
    · intro hx
      exact ⟨_, hOldMem.mpr hx, hπ x⟩
  let R' : NativePenaltyRegion l₂.group := ⟨R.rank, κ, hi, hs, hd, v,
    original_regular_cut_piece_side_unique l₂.group κ hi hs hd v Y hInt (congrArg closure hInt) hFront⟩
  have hCusp : R'.cusps = R.cusps := by
    let : DiscreteTopology (sourceDeck B.surface) :=
      WP.V5.Stage1.CollarLifted.actual_sourceDeck_discrete B.surface
    let : IsCancelSMul (sourceDeck B.surface) ℍ := by
      rw [isCancelSMul_iff_eq_one_of_smul_eq]
      exact sourceDeck_free B.surface
    have hC := coherentChamberCuspEquiv (sourceDeck B.surface) l₁ l₂ F₁ F₂ z hCut
    have hz' := GlobalFactory.lift_mem l₂.group F₂ v
    have hIm : ambientComponentImage l₂.group F₂ (GlobalFactory.lift l₂.group F₂ v) =
        ambientComponentImage l₂.group F₂ z := (factory_image_eq l₂.group F₂ z hz₂).symm
    exact (RegionCompletion.component_cusp_card_of_sameImage l₂.group F₂ F₂ _ z hz' hIm).trans
      (Nat.card_congr hC).symm
  have hArea : OrbitSurface.area l₂.group R'.region = OrbitSurface.area l₁.group R.region := by
    have h₁ : MeasurePreserving q₁ (OrbitSurface.area l₁.group) B.surface.area :=
      sourceIsometry_area B.surface hc l₁
    have h₂ : MeasurePreserving q₂ (OrbitSurface.area l₂.group) B.surface.area :=
      sourceIsometry_area B.surface hc l₂
    have hMeas : MeasurableSet (q₁ '' R.region) :=
      (q₁.toHomeomorph.isClosedMap _ isClosed_closure).measurableSet
    have hq₁ := h₁.measure_preimage hMeas.nullMeasurableSet
    have hq₂ := h₂.measure_preimage hMeas.nullMeasurableSet
    rw [preimage_image_eq _ q₁.injective] at hq₁
    have hPre : q₂ ⁻¹' (q₁ '' R.region) = R'.region := by
      change _ = Y
      rw [← hYY]
      ext p
      constructor
      · rintro ⟨z, hz, h⟩
        exact ⟨z, hz, q₂.injective ((q₂.apply_symm_apply _).trans h)⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, (q₂.apply_symm_apply _).symm⟩
    rw [hPre] at hq₂
    exact hq₂.trans hq₁.symm
  have hPer : (Measure.hausdorffMeasure 1 (frontier R'.region) : ℝ≥0∞) =
      (Measure.hausdorffMeasure 1 (frontier R.region) : ℝ≥0∞) := by
    have he := q.toHomeomorph.image_frontier R.region
    change q '' frontier R.region = frontier (q '' R.region) at he
    have hY : R'.region = Y := rfl
    rw [hYY, ← hY] at he
    rw [← he]
    exact q.isometry.hausdorffMeasure_image (Or.inl zero_le_one) _
  exact ⟨R', rfl, hCusp, fun β => by unfold NativePenaltyRegion.ratio; rw [hPer, hCusp, hArea]⟩

end WP.V5.Stage1.DenseCuspZero
