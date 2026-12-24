import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginExactVisitAngles

/-! Both genuine vertices of a true red visit have finite abscissas in
each of its two marked original root frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- The two actual edge endpoints lie in the closed Klein disk and
develop to finite horizontal boundary coordinates in both marked
root copies of that same edge. -/
theorem actual_finite_ordinary_marked_visit_endpoints_valid (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (d δ ε : R.cusps.lift.group) :
    let P := finiteOriginUnitFrame t R
    let G := finiteOriginKleinTileCorner t R (v,d)
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G j) = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G (j+1)) = Complex.I →
    ∀ u : Vertex (.inl t.val), (u = v ∨ u = w) →
      let q := finiteOriginKleinDualCenter t R (u,d)
      q ∈ closedBall (0:ℂ) 1 ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) q ≠ Complex.I ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) q ≠ Complex.I := by
  intro P G S T hS hT
  let Q (u : Vertex (.inl t.val)) := finiteOriginKleinDualCenter t R (u,d)
  let Valid (p : ℂ) : Prop := p ∈ closedBall (0:ℂ) 1 ∧
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) p ≠ Complex.I ∧
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) p ≠ Complex.I
  obtain ⟨_,hArc⟩ := actual_finite_ordinary_seam_marked_root_red_arc t R hN v w j k hSide d δ ε hS hT
  have hFinite (z : ℍ) : Valid (klein z) := by
    have hNot (A : SL(2,ℝ)) : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) (klein z) ≠ Complex.I := by
      rw [kleinAction_klein]
      intro h
      have hh := klein_norm_lt_one (A • z)
      rw [show klein (A • z) = Complex.I from h,Complex.norm_I] at hh
      exact (lt_irrefl _) hh
    exact ⟨by simpa only [mem_closedBall,dist_zero_right] using (klein_norm_lt_one z).le,hNot S,hNot T⟩
  have hIdeal (y : ℍ) (p : ℂ) (hp : ‖p‖ = 1)
      (hE : ∀ z : ℍ, klein z ∈ segment ℝ (klein y) p → klein z ∈ segment ℝ (Q v) (Q w)) :
      Valid p := by
    refine ⟨by simpa only [mem_closedBall,dist_zero_right] using hp.le,?_,?_⟩
    · exact (finiteOrigin_root_red_ray_abscissas_under_frame t R y p hp S
        (fun z hz => (hArc z (hE z hz)).1)).1
    · exact (finiteOrigin_root_red_ray_abscissas_under_frame t R y p hp T
        (fun z hz => (hArc z (hE z hz)).2.1)).1
  have hEither (u : Vertex (.inl t.val)) : (∃ y : ℍ, Q u = klein y) ∨ ‖Q u‖ = 1 := by
    have h := (actual_finite_atlas_plane_eq_dual_support t R (u,d)).2.2
    cases hu : vertexAngles (.inl t.val) u with
    | none =>
      simp only [hu] at h
      change Q u = finiteOriginKleinTileCorner t R (u,d) 2 at h
      exact .inr (h ▸ finiteOriginKleinTileCorner_norm t R (u,d) 2)
    | some ab =>
      simp only [hu] at h
      obtain ⟨y,_,_,hy⟩ := h
      exact .inl ⟨((d:SL(2,ℝ))*finiteOriginKleinChart t R u) • y,hy⟩
  have hCubic (u : Vertex (.inl t.val)) (hu : (vertexAngles (.inl t.val) u).isSome) :
      ∃ y : ℍ, Q u = klein y := by
    obtain ⟨ab,hab⟩ := Option.isSome_iff_exists.mp hu
    have h := (actual_finite_atlas_plane_eq_dual_support t R (u,d)).2.2
    simp only [hab] at h
    obtain ⟨y,_,_,hy⟩ := h
    exact ⟨((d:SL(2,ℝ))*finiteOriginKleinChart t R u) • y,hy⟩
  have hBoth : Valid (Q v) ∧ Valid (Q w) := by
    rcases actual_finiteAtlas_ordinary_side_has_cubic t.val hN v w j k hSide with hv | hw
    · obtain ⟨y,hy⟩ := hCubic v hv
      refine ⟨hy ▸ hFinite y,?_⟩
      rcases hEither w with ⟨z,hz⟩ | hNw
      · exact hz ▸ hFinite z
      · apply hIdeal y (Q w) hNw
        intro z hz
        rwa [hy]
    · obtain ⟨y,hy⟩ := hCubic w hw
      refine ⟨?_,hy ▸ hFinite y⟩
      rcases hEither v with ⟨z,hz⟩ | hNv
      · exact hz ▸ hFinite z
      · apply hIdeal y (Q v) hNv
        intro z hz
        rwa [hy,segment_symm]
  intro u hu
  rcases hu with rfl | rfl
  · exact hBoth.1
  · exact hBoth.2

end WP.V5.Brownian.BC
