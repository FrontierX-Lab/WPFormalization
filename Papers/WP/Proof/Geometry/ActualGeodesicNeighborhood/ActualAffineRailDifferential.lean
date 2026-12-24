import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.SignedVertexRailDifferential
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.KleinRailRightEndpoint
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.SmoothDartRibbonBlend
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualVertexRailGeometry

/-! The signed radial differential of each actual end rail is positive
in the common oriented edge chart after the genuine deck change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet WP.Geometry.EuclideanConvexFan

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable {N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)} {R : NetworkRotation N}
variable {x : OrbitSurface Γ} {a : DartAt N x → ℝ}

theorem exists_actual_initial_rail_differential
    (C : ActualVertexRailChart N R x a) (i : Fin C.n) (side : Bool) (B : ℂ)
    (hAB : klein C.center ≠ B) (c : ℝ) (hc : 0 < c)
    (hDir : B-klein C.center = c • unitRay (a (C.dart i)))
    (coordinate₀ : ℝ → ℝ) (s k : ℝ) (hCoordinate : HasStrictDerivAt coordinate₀ k s) (hCoordinates : 0 < coordinate₀ s) :
    ∃ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      HasStrictFDerivAt (fun p : ℝ × ℝ => kleinOrientedEdgeFrame (klein C.center) B hAB
        (C.railPoint i (!side) (coordinate₀ p.1) (if side then p.2 else -p.2))) L (s,0) ∧
      0 < (L (0,1)).2 := by
  let A := klein C.center
  let F := kleinOrientedEdgeFrame A B hAB
  let f := fun p : ℝ × ℝ => C.railPoint i (!side) (coordinate₀ p.1) (if side then p.2 else -p.2)
  obtain ⟨D,u,hD,hU,hTrans⟩ :=
    exists_signed_vertex_rail_strict_differential C.model i (!side) side A coordinate₀ s k hCoordinate hCoordinates
  have hD' : HasStrictFDerivAt f D (s,0) := hD
  have hFrame := kleinOrientedEdgeFrame_hasStrictFDerivAt A B hAB (f (s,0))
  refine ⟨(kleinOrientedEdgeLinear A B).comp D,hFrame.comp (s,0) hD',?_⟩
  change 0 < (kleinOrientedEdgeLinear A B (D (0,1))).2
  rw [kleinOrientedEdgeLinear_snd_pos_iff _ _ hAB,hDir,hU,cross_smul_left]
  exact mul_neg_of_pos_of_neg hc (signed_initial_vertex_rail_transverse side _ u hTrans)

theorem exists_actual_terminal_rail_differential
    (C : ActualVertexRailChart N R x a) (i : Fin C.n) (side : Bool)
    (γ : Γ) (A B : ℂ) (hAB : A ≠ B) (s : ℝ) (hs : s < 1) (z : ℍ)
    (hz : klein (γ • z) = A + s • (B-A)) (hx : klein (γ • C.center) = B)
    (coordinate₁ : ℝ → ℝ) (k : ℝ) (hCoordinate : HasStrictDerivAt coordinate₁ k s) (hCoordinates : 0 < coordinate₁ s)
    (hDir : klein z - klein C.center = coordinate₁ s • unitRay (a (C.dart i))) (G : ℂ → ℂ)
    (hG : G =ᶠ[𝓝 (klein z)]
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))) :
    ∃ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      HasStrictFDerivAt (fun p : ℝ × ℝ => kleinOrientedEdgeFrame A B hAB
        (G (C.railPoint i side (coordinate₁ p.1) (if side then p.2 else -p.2)))) L (s,0) ∧
      0 < (L (0,1)).2 := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))
  let f := fun p : ℝ × ℝ => C.railPoint i side (coordinate₁ p.1) (if side then p.2 else -p.2)
  obtain ⟨D,u,hD,hU,hTrans⟩ :=
    exists_signed_vertex_rail_strict_differential C.model i side side (klein C.center) coordinate₁ s k hCoordinate hCoordinates
  have hD' : HasStrictFDerivAt f D (s,0) := hD
  have hFloor : f (s,0) = klein z := by
    change C.railPoint i side (coordinate₁ s) (if side then (0 : ℝ) else -0) = klein z
    have hZero : (if side then (0 : ℝ) else -0) = 0 := by cases side <;> simp
    rw [hZero,ActualVertexRailChart.railPoint,C.model.floor _ _ _ hCoordinates.le]
    change klein C.center + coordinate₁ s • unitRay (a (C.dart i)) = _
    rw [←hDir]
    abel
  have hStrict := (hasStrictFDerivAt_actual_kleinAction g (klein z) (klein_norm_lt_one z)).congr_of_eventuallyEq
    hG.symm
  rw [←hFloor] at hStrict
  have hComp := hStrict.comp (s,0) hD'
  have hFrame := kleinOrientedEdgeFrame_hasStrictFDerivAt A B hAB (G (f (s,0)))
  refine ⟨_,hFrame.comp (s,0) hComp,?_⟩
  rw [hFloor]
  change 0 < (kleinOrientedEdgeLinear A B (kleinChartDerivative g (klein z) (D (0,1)))).2
  have h := actual_deck_terminal_radial_clockwise_iff Γ γ A B hAB z C.center s hs hz hx (D (0,1))
  dsimp only at h
  rw [h,hDir,hU,cross_smul_left]
  exact mul_pos hCoordinates (signed_vertex_rail_transverse side _ u hTrans)

end WP.V5.Stage1.GeodesicNeighborhood
