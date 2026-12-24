import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorPrimitives
import Papers.WP.Proof.Geometry.JointCarrierArea.NullProjection
import Mathlib.Algebra.Field.Periodic

/-! Closed and area-null carriers of the originally selected geodesics. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge

namespace WP.Spectral.RelativeGeodesic

private theorem isCompact_selectedPrimitiveTrace {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (c : Classes.Primitive Γ) :
    IsCompact (Classes.trace Γ c) := by
  let u := Classes.representative Γ c
  let γ := (deckEquiv Γ).symm u.deck
  let q := OrbitSurface.projection Γ ∘ u.axis
  have hDeck : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hPeriodic : Function.Periodic q u.period := by
    intro t
    have ht := u.translates t
    rw [hDeck, deckEquiv_apply] at ht
    change OrbitSurface.projection Γ (u.axis (t + u.period)) = OrbitSurface.projection Γ (u.axis t)
    rw [← ht]
    exact OrbitSurface.projection_smul Γ γ _
  change IsCompact (OrbitSurface.projection Γ '' range u.axis)
  rw [← range_comp, ← hPeriodic.image_Icc u.period_pos 0]
  exact isCompact_Icc.image ((OrbitSurface.continuous_projection Γ).comp u.isometry.continuous)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C
local notation "wall" => finiteCutTrace Δ hf F hs hd z hz

/-- The original union of the selected wall traces is closed on the same cut. -/
theorem finiteCut_terminal_wallCarrier_closed (S : Finset (Classes.Primitive Γ)) :
    IsClosed (⋃ c ∈ S, wall c) := by
  refine isClosed_biUnion_finset (fun c _ => ?_)
  let val : X → OrbitSurface Γ := Subtype.val
  let T : Set X := wall c
  have hImage : val '' T = Classes.trace Γ c :=
    finiteCutTrace_values Δ hf F hs hd z hz c
  have hTrace : T = val ⁻¹' Classes.trace Γ c :=
    (Set.preimage_image_eq T Subtype.val_injective).symm.trans (congrArg (preimage val) hImage)
  change IsClosed T
  rw [hTrace]
  exact (isCompact_selectedPrimitiveTrace c).isClosed.preimage continuous_subtype_val

/-- The original nonboundary criterion makes the selected wall union area-null
in the same cut. -/
theorem finiteCut_terminal_wallCarrier_null
    (S : Finset (Classes.Primitive Γ))
    (hInterior : ∀ c ∈ S, ¬ Classes.trace Γ c ⊆ frontier (imageDomain Γ C)) :
    canonicalArea Γ C (⋃ c ∈ S, wall c) = 0 := by
  apply (measure_biUnion_null_iff S.countable_toSet).mpr
  intro c hc
  let Q := finiteCutQuotientSurface Δ hf F hs hd z hz
  let a := finiteCutAxis Δ hf F hs hd z hz c
  change Q.area (Q.project '' range a.axis) = 0
  have hDomain : range a.axis ⊆ interior Q.domain := by
    change range (Classes.representative Γ c).axis ⊆ interior C
    rw [pieceDomain_interior_eq_component Δ F z hz]
    exact interiorCutPrimitive_axis_subset Δ F z hz ⟨c, hInterior c hc⟩
  exact WP.V5.Stage1.JointCarrierArea.source_project_null_interior Q (range a.axis)
    a.isometry.isClosedEmbedding.isClosed_range.measurableSet
    (WP.V5.Stage1.JointCarrierArea.primitive_axis_volume_zero_without_lift Q a) hDomain

private theorem terminal_canonicalArea_singleton_zero (q : X) :
    canonicalArea Γ C {q} = 0 := by
  obtain ⟨p, hp⟩ := OrbitSurface.projection_surjective Γ q.val
  calc
    _ = OrbitSurface.area Γ (OrbitSurface.projection Γ '' {p}) := by
      rw [canonicalArea_apply Γ C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z),
        image_singleton, image_singleton, hp]
    _ = (volume : Measure ℍ) {p} :=
      OrbitSurface.area_image Γ (measurableSet_singleton p) (Set.injOn_singleton _ _)
    _ = 0 := by
      rw [UpperHalfPlane.volume_eq_lintegral, image_singleton]
      exact setLIntegral_measure_zero _ _ (measure_singleton _)

include hz in
/-- Physical cuff remnants and the finitely many null centers have zero
canonical area in the actual cut. -/
theorem finiteCut_terminal_remnants_null (ignored points : Set X)
    (hPoints : points.Finite) (hIgnored : ignored ⊆ boundary Γ C ∪ points) :
    canonicalArea Γ C ignored = 0 := by
  let μ := canonicalArea Γ C
  haveI : NullSingletonClass μ := ⟨terminal_canonicalArea_singleton_zero Δ F z⟩
  have hb : μ (boundary Γ C) = 0 := pieceDomain_boundary_area_zero Δ F z hz
  have hp : μ points = 0 := hPoints.measure_zero μ
  exact measure_mono_null hIgnored (measure_union_null hb hp)

end WP.Spectral.RelativeGeodesic
