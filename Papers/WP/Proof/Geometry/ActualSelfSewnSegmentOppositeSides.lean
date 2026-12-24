import Papers.WP.Proof.Geometry.ActualFiniteCutSideStabilizer

/-! The two lifts of a sewn segment approach its physical cuff from
opposite actual sides in one original Klein chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

/-- If the original ambient deck sewing identifies two intrinsic shore
points, it sends the terminal open arc into the opposite halfplane from
the initial one. The coorientation is the original chamber orientation. -/
theorem actual_self_sewn_segment_opposite_klein_sides
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (a : ℝ → ℍ) (ha : Continuous a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (h₀ : a 0 ∈ frontier (pieceDomain Δ F z))
    (hInt : ∀ t ∈ Ioo 0 ℓ, a t ∈ cutComponent Δ F z)
    (hDistinct : OrbitSurface.projection (pieceGroup Δ F z) (a 0) ≠
      OrbitSurface.projection (pieceGroup Δ F z) (a ℓ))
    (δ : Δ) (hδ : δ • a 0 = a ℓ) :
    ∃ (c : Classes.Primitive Δ) (g : Δ) (ε : ℝ), c ∈ F ∧ 0 < ε ∧ ε < ℓ ∧
      a 0 ∈ axisLift Δ c g ∧
      let b := centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c g)) (klein z)
      (∀ t ∈ Ioo 0 ε, b (klein (a t)) < 0) ∧
      ∀ t ∈ Ioo (ℓ - ε) ℓ, 0 < b (klein (δ⁻¹ • a t)) := by
  obtain ⟨c, g, r, hc, hr, hWall, _, hGerm⟩ := pieceDomain_full_halfplane_germ Δ F hs hd z hz _ h₀
  let b := centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c g)) (klein z)
  have hInv : δ⁻¹ • a ℓ = a 0 := by rw [← hδ, inv_smul_smul]
  have hMove : ContinuousAt (fun t => klein (δ⁻¹ • a t)) ℓ :=
    (continuous_klein.comp (continuous_const_smul (δ⁻¹ : Δ) |>.comp ha)).continuousAt
  obtain ⟨d, hd₀, hD⟩ := Metric.continuousAt_iff.mp hMove r hr
  let ε := min (d / 2) (ℓ / 2)
  have hε : 0 < ε := lt_min (half_pos hd₀) (half_pos hℓ)
  have hεd : ε < d := (min_le_left _ _).trans_lt (half_lt_self hd₀)
  have hεℓ : ε < ℓ := (min_le_right _ _).trans_lt (half_lt_self hℓ)
  refine ⟨c, g, ε, hc, hε, hεℓ, (axisLift_eq_normalized Δ c g).symm ▸ hWall, ?_, ?_⟩
  · intro t ht
    exact component_oriented_strict Δ F z hz c hc g _ (hInt t ⟨ht.1, ht.2.trans hεℓ⟩)
  · intro t ht
    have ht' : t ∈ Ioo 0 ℓ := ⟨by linarith only [ht.1, hεℓ], ht.2⟩
    let w := δ⁻¹ • a t
    have hw : klein w ∈ ball (klein (a 0)) r := by
      rw [← hInv, mem_ball]
      apply hD
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
      linarith only [ht.1, hεd]
    have hNotCut : w ∈ cutOpen Δ F := by
      change OrbitSurface.projection Δ (δ⁻¹ • a t) ∉ cutTrace Δ F
      rw [OrbitSurface.projection_smul]
      exact cutComponent_subset Δ F z (hInt t ht')
    have hNZ : b (klein w) ≠ 0 := by
      intro hZero
      have hwLine := (boundaryAxisAffine_zero_iff _ w).mp
        ((centerOrientedAffine_zero _ _ _).mp hZero)
      have hwLift : w ∈ axisLift Δ c g := (axisLift_eq_normalized Δ c g).symm ▸ hwLine
      exact hNotCut (by
        rw [upstairsCut_eq_union]
        exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨⟨c, hc, g, rfl⟩, hwLift⟩⟩)
    apply lt_of_le_of_ne ?_ hNZ.symm
    by_contra! hn
    obtain ⟨u, hu, hU⟩ :=
      ((hGerm (klein w) hw).1).mpr (show b (klein w) < 0 from hn)
    have hwU : w ∈ cutComponent Δ F z := klein_injective hU ▸ hu
    have hStab := mem_pieceStabilizer_of_point Δ F z δ⁻¹ (a t) (hInt t ht') hwU
    let d : pieceGroup Δ F z :=
      ⟨δ⁻¹, Subgroup.mem_map.mpr ⟨δ⁻¹, hStab, rfl⟩⟩
    have hEnd : d • a ℓ = a 0 := hInv
    exact hDistinct (((OrbitSurface.projection_eq_iff (pieceGroup Δ F z) (a ℓ) (a 0)).mpr
      ⟨d, hEnd⟩).symm)

end WP.Geometry.HyperbolicModel.FiniteCut
