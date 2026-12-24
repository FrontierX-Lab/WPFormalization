import Papers.WP.Proof.Geometry.ActualCutShoreJoiningSegment

/-! The actual cut quotient separates the two intrinsic shores while its
original projection can sew their chosen endpoints into a single point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial
open WP.External.ShortLoopStraighteningGeometry

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "K" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "q" =>
  boundaryProjection K C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
local notation "π" => OrbitSurface.projection Δ

include hs hd hz in
/-- Endpoints in distinct intrinsic shore components have a shortest
embedded cut-chamber arc. The chosen endpoint above the second projected
point may move by the actual intrinsic deck group. -/
theorem exists_actual_shortest_intrinsic_shore_segment (x y : ℍ)
    (hx : x ∈ frontier C) (hy : y ∈ frontier C)
    (hNe : ConnectedComponents.mk (q ⟨x, hx⟩) ≠ ConnectedComponents.mk (q ⟨y, hy⟩)) :
    ∃ (g : K) (a : ℝ → ℍ) (ℓ : ℝ), 0 < ℓ ∧ Isometry a ∧
      a 0 = x ∧ a ℓ = g • y ∧
      (∀ t ∈ Ioo 0 ℓ, a t ∈ cutComponent Δ F z) ∧
      InjOn (π ∘ a) (Ioo 0 ℓ) := by
  have hSep : OrbitSurface.projection K x ≠ OrbitSurface.projection K y := by
    intro h
    apply hNe
    exact congrArg ConnectedComponents.mk (Subtype.ext (Subtype.ext h))
  obtain ⟨g, a, ℓ, hℓ, ha, h₀, h₁, _, _, hInj⟩ :=
    OrbitSurface.exists_actual_shortest_projected_segment K x y hSep
  have h₀D : a 0 ∈ C := h₀ ▸ (pieceDomain_closed Δ F z).frontier_subset hx
  have h₁D : a ℓ ∈ C := h₁ ▸ pieceDomain_invariant Δ F z g y
    ((pieceDomain_closed Δ F z).frontier_subset hy)
  have hNo c (hc : c ∈ F) (d : Δ) (hA : a 0 ∈ axisLift Δ c d) :
      a ℓ ∉ axisLift Δ c d := by
    intro hB
    rw [h₀] at hA
    rw [h₁] at hB
    let P := liftFrame Δ c d
    have hP : range (conjugateAxis P) ⊆ frontier C := by
      rw [← axisLift_eq_normalized]
      exact cut_lift_whole_frontier Δ F hs hd z hz c hc d x hA hx
    obtain ⟨s, hs₀⟩ : x ∈ range (conjugateAxis P) := (axisLift_eq_normalized Δ c d) ▸ hA
    obtain ⟨t, ht⟩ : g • y ∈ range (conjugateAxis P) := (axisLift_eq_normalized Δ c d) ▸ hB
    have hmemX := (boundaryLineTrace_mem_iff K C (pieceDomain_invariant Δ F z)
      (pieceDomain_closed Δ F z) P hP (q ⟨x, hx⟩)).mpr
      ⟨s,congrArg (OrbitSurface.projection K) hs₀⟩
    have hmemY := (boundaryLineTrace_mem_iff K C (pieceDomain_invariant Δ F z)
      (pieceDomain_closed Δ F z) P hP (q ⟨y, hy⟩)).mpr
      ⟨t,(congrArg (OrbitSurface.projection K) ht).trans (OrbitSurface.projection_smul K g y)⟩
    have hConn := boundaryLineTrace_eq_component K C (pieceDomain_invariant Δ F z)
      (pieceDomain_closed Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
      P hP (q ⟨x, hx⟩) hmemX
    have hmem : q ⟨y, hy⟩ ∈ connectedComponent (q ⟨x, hx⟩) := hConn ▸ hmemY
    exact hNe (ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hmem))
  have hInt := actual_open_chord_in_cut_chamber_of_no_common_wall Δ F hs hd z hz a ha ℓ h₀D h₁D hNo
  refine ⟨g, a, ℓ, hℓ, ha, h₀, h₁, hInt, ?_⟩
  intro s hs₀ t ht he
  exact hInj ⟨hs₀.1.le,hs₀.2.le⟩ ⟨ht.1.le,ht.2.le⟩
    ((component_projection_eq_iff Δ F z (a s) (a t) (hInt s hs₀) (hInt t ht)).mpr he)

include hs hd hz in
/-- The same projected sewn loop keeps its exact ambient deck endpoint and
the original intrinsic open chamber. -/
theorem exists_original_sewn_segment_loop_from_two_shore_points (x y : ℍ)
    (hx : x ∈ frontier C) (hy : y ∈ frontier C)
    (hNe : ConnectedComponents.mk (q ⟨x, hx⟩) ≠ ConnectedComponents.mk (q ⟨y, hy⟩))
    (hGlue : π x = π y) :
    ∃ (f : ClosedLoop (OrbitSurface Δ)) (a : ℝ → ℍ) (ℓ : ℝ) (δ : Δ),
      0 < ℓ ∧ Isometry a ∧ a 0 = x ∧ δ • a 0 = a ℓ ∧
      (∀ t ∈ Ioo 0 ℓ, a t ∈ cutComponent Δ F z) ∧
      OrbitSurface.projection K (a 0) ≠ OrbitSurface.projection K (a ℓ) ∧
      (∀ t : unitInterval, f.map t = π (a (ℓ * t.val))) ∧
      f.Simple ∧ f.trace ∩ cutTrace Δ F = {π x} := by
  obtain ⟨g, a, ℓ, hℓ, ha, h₀, h₁, hInt, hInj⟩ :=
    exists_actual_shortest_intrinsic_shore_segment Δ F hs hd z hz x y hx hy hNe
  let gΔ : Δ := ⟨g, pieceGroup_le Δ F z g.property⟩
  have hY : π (a ℓ) = π y := by
    rw [h₁]
    exact OrbitSurface.projection_smul Δ gΔ y
  have hDistinct : OrbitSurface.projection K (a 0) ≠ OrbitSurface.projection K (a ℓ) := by
    rw [h₀, h₁, OrbitSurface.projection_smul]
    intro h
    exact hNe (congrArg ConnectedComponents.mk (Subtype.ext (Subtype.ext h)))
  obtain ⟨δ, hδ⟩ := (OrbitSurface.projection_eq_iff Δ (a 0) (a ℓ)).mp
    (by rw [h₀, hY, hGlue])
  let f : ClosedLoop (OrbitSurface Δ) :=
    ⟨⟨fun t => π (a (ℓ * t.val)), (OrbitSurface.continuous_projection Δ).comp
        (ha.continuous.comp (continuous_const.mul continuous_subtype_val))⟩, by
      change π (a (ℓ * (0 : ℝ))) = π (a (ℓ * (1 : ℝ)))
      rwa [mul_zero,mul_one,h₀,hY]⟩
  have hXcut : π x ∈ cutTrace Δ F := pieceDomain_frontier_subset_cut Δ F z hz hx
  have hAway {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) : f.map t ∉ cutTrace Δ F := by
    have ht0 : 0 < t.val := lt_of_le_of_ne t.property.1 (fun h => h0 (Subtype.ext h.symm))
    have ht1 : t.val < 1 := lt_of_le_of_ne t.property.2 (fun h => h1 (Subtype.ext h))
    have ht : ℓ * t.val ∈ Ioo 0 ℓ := ⟨mul_pos hℓ ht0, by nlinarith only [hℓ,ht1]⟩
    exact cutComponent_subset Δ F z (hInt _ ht)
  have hZero : f.map 0 = π x := by
    change π (a (ℓ * (0 : ℝ))) = _
    rw [mul_zero,h₀]
  have hOne : f.map 1 = π x := f.closed.symm.trans hZero
  refine ⟨f, a, ℓ, δ, hℓ, ha, h₀, hδ, hInt, hDistinct, fun _ => rfl, ?_, ?_⟩
  · intro s hs₀ t ht₀ he
    have hs1 : s ≠ 1 := hs₀.2.ne
    have ht1 : t ≠ 1 := ht₀.2.ne
    by_cases hs : s = 0
    · subst s
      by_contra ht
      have ht' : t ≠ 0 := fun h => ht h.symm
      exact hAway ht' ht1 (he ▸ (hZero ▸ hXcut))
    · have ht : t ≠ 0 := by
        intro hz₀
        subst t
        exact hAway hs hs1 (he.symm ▸ (hZero ▸ hXcut))
      have hsP : ℓ * s.val ∈ Ioo 0 ℓ := by
        have hs' : 0 < s.val := lt_of_le_of_ne s.property.1 (fun h => hs (Subtype.ext h.symm))
        have hs'' : s.val < 1 := hs₀.2
        exact ⟨mul_pos hℓ hs', by nlinarith only [hℓ,hs'']⟩
      have htP : ℓ * t.val ∈ Ioo 0 ℓ := by
        have ht' : 0 < t.val := lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm))
        have ht'' : t.val < 1 := ht₀.2
        exact ⟨mul_pos hℓ ht', by nlinarith only [hℓ,ht'']⟩
      exact Subtype.ext (mul_left_cancel₀ hℓ.ne' (hInj hsP htP he))
  · ext p
    constructor
    · rintro ⟨⟨t,rfl⟩,ht⟩
      by_cases h0 : t = 0
      · exact mem_singleton_iff.mpr (h0 ▸ hZero)
      · by_cases h1 : t = 1
        · exact mem_singleton_iff.mpr (h1 ▸ hOne)
        · exact (hAway h0 h1 ht).elim
    · rintro hp
      obtain rfl := mem_singleton_iff.mp hp
      exact ⟨⟨0,hZero⟩,hXcut⟩


include hs hd hz in
/-- When the two distinct physical shores project to the same original
point, sewing the actual arc gives a simple projected loop meeting the
entire original cut exactly at that point. -/
theorem exists_original_simple_loop_from_two_shore_points (x y : ℍ)
    (hx : x ∈ frontier C) (hy : y ∈ frontier C)
    (hNe : ConnectedComponents.mk (q ⟨x, hx⟩) ≠ ConnectedComponents.mk (q ⟨y, hy⟩))
    (hGlue : π x = π y) :
    ∃ (f : ClosedLoop (OrbitSurface Δ)) (a : ℝ → ℍ) (ℓ : ℝ),
      0 < ℓ ∧ Isometry a ∧ a 0 = x ∧
      (∀ t : unitInterval, f.map t = π (a (ℓ * t.val))) ∧
      f.Simple ∧ f.trace ∩ cutTrace Δ F = {π x} := by
  obtain ⟨f, a, ℓ, _, hℓ, ha, h₀, _, _, _, hMap, hSimple, hOnly⟩ :=
    exists_original_sewn_segment_loop_from_two_shore_points Δ F hs hd z hz x y hx hy hNe hGlue
  exact ⟨f, a, ℓ, hℓ, ha, h₀, hMap, hSimple, hOnly⟩

end WP.Geometry.HyperbolicModel.FiniteCut
