import Papers.WP.Proof.Geometry.ActualQuotientShortestSegment
import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Surgery
import Papers.WP.Proof.Geometry.ActualFiniteCutSideStabilizer
import Papers.WP.Proof.Geometry.ActualFiniteCutBoundaryCatalog

/-! Chords between separate physical shores lie in the original chamber
interior, including the two formal shores of one self-paired cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.V5.Stage1.FirstExteriorArc

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

include hs hd hz in
/-- Any contact in the open original geodesic chord would force both
endpoints onto the same original complete cut lift. -/
theorem actual_open_chord_in_cut_chamber_of_no_common_wall
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ)
    (h₀ : a 0 ∈ pieceDomain Δ F z) (h₁ : a ℓ ∈ pieceDomain Δ F z)
    (hNo : ∀ c ∈ F, ∀ g : Δ, a 0 ∈ axisLift Δ c g → a ℓ ∉ axisLift Δ c g) :
    ∀ t ∈ Ioo 0 ℓ, a t ∈ cutComponent Δ F z := by
  intro t ht
  have hℓ : 0 < ℓ := ht.1.trans ht.2
  have htI : t ∈ uIcc 0 ℓ := by rw [uIcc_of_le hℓ.le]; exact ⟨ht.1.le, ht.2.le⟩
  have htD := pieceDomain_geodesicallyConvex Δ F z a ha 0 ℓ h₀ h₁ t htI
  by_contra htU
  have hi : a t ∉ interior (pieceDomain Δ F z) := by
    rwa [pieceDomain_interior_eq_component Δ F z hz]
  have hf : a t ∈ frontier (pieceDomain Δ F z) := by
    rw [(pieceDomain_closed Δ F z).frontier_eq]
    exact ⟨htD, hi⟩
  obtain ⟨c, g, _, hc, _, hLine, _, _⟩ := pieceDomain_full_halfplane_germ Δ F hs hd z hz _ hf
  let l := centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c g)) (klein z)
  have hZero : l (klein (a t)) = 0 := (centerOrientedAffine_zero _ _ _).mpr
    ((boundaryAxisAffine_zero_iff _ _).mpr hLine)
  have hA := pieceDomain_oriented_nonpos Δ F z hz c hc g (a 0) h₀
  have hB := pieceDomain_oriented_nonpos Δ F z hz c hc g (a ℓ) h₁
  have hBetween := metric_between_mem_klein_segment (a 0) (a ℓ) (a t)
    (isometric_triangle_eq a ha 0 t ℓ htI)
  have hLeft : klein (a 0) ≠ klein (a t) :=
    fun e => ht.1.ne (ha.injective (klein_injective e))
  have hRight : klein (a ℓ) ≠ klein (a t) :=
    fun e => ht.2.ne' (ha.injective (klein_injective e))
  obtain ⟨u, v, hu, hv, huv, hEq⟩ := mem_openSegment_of_ne_left_right hLeft hRight hBetween
  have hComb := Convex.combo_affine_apply (f := l.toAffineMap)
    (x := klein (a 0)) (y := klein (a ℓ)) huv
  change l (u • klein (a 0) + v • klein (a ℓ)) =
    u * l (klein (a 0)) + v * l (klein (a ℓ)) at hComb
  have hSum : u * l (klein (a 0)) + v * l (klein (a ℓ)) = 0 := by
    rw [← hComb, hEq, hZero]
  have hZA : l (klein (a 0)) = 0 := by
    apply le_antisymm hA
    by_contra! h
    have h₀ := mul_neg_of_pos_of_neg hu h
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hv.le hB
    linarith only [h₀, h₁, hSum]
  have hZB : l (klein (a ℓ)) = 0 := by
    rw [hZA, mul_zero, zero_add] at hSum
    exact (mul_eq_zero.mp hSum).resolve_left hv.ne'
  apply hNo c hc g
  · rw [axisLift_eq_normalized]
    exact (boundaryAxisAffine_zero_iff _ _).mp ((centerOrientedAffine_zero _ _ _).mp hZA)
  · rw [axisLift_eq_normalized]
    exact (boundaryAxisAffine_zero_iff _ _).mp ((centerOrientedAffine_zero _ _ _).mp hZB)

end WP.Geometry.HyperbolicModel.FiniteCut
