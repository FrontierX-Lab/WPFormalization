import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginMarkedRootArcs
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootContourDirection
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootRedCubicEdge

/-! The increasing coordinate on either marked copy of a true cubic
seam runs from its specified starting endpoint to its specified end. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- The two actual marked visits of an ordinary edge between cubic
vertices have opposite orientations, with their endpoints marked by
the very same ideal seam corners in the two adjacent triangles. -/
theorem actual_finite_cubic_seam_marked_root_visit_intervals (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (ab ef : ℝ × ℝ)
    (hv : vertexAngles (.inl t.val) v = some ab)
    (hw : vertexAngles (.inl t.val) w = some ef)
    (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (d δ ε : R.cusps.lift.group) (y z : ℍ)
    (hy : finiteOriginKleinDualCenter t R (v,d) = klein y)
    (hz : finiteOriginKleinDualCenter t R (w,d) = klein z) :
    let P := finiteOriginUnitFrame t R
    let G := finiteOriginKleinTileCorner t R (v,d)
    let H := finiteOriginKleinTileCorner t R (w,d)
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    let E := klein ⁻¹' segment ℝ (klein y) (klein z)
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G j) = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G (j+1)) = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (H (k+1)) = Complex.I ∧
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (H k) = Complex.I ∧
    (S • z).re < (S • y).re ∧ (T • y).re < (T • z).re ∧
    (fun u : ℍ => (S • u).re) '' E = Icc (S • z).re (S • y).re ∧
    (fun u : ℍ => (T • u).re) '' E = Icc (T • y).re (T • z).re := by
  intro P G H S T E hS hT
  have hPair := actual_finite_klein_seam_corners R.geometry.atlas v w j k hSide
    (finiteOriginKleinChart t R v) (finiteOriginKleinChart t R w) (d:SL(2,ℝ))
    (finiteOriginKleinChart_mk t R v) (finiteOriginKleinChart_mk t R w)
  have hHs : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (H (k+1)) = Complex.I := by
    rw [←show G j = H (k+1) from hPair.1]
    exact hS
  have hHt : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (H k) = Complex.I := by
    rw [←show G (j+1) = H k from hPair.2.1]
    exact hT
  have hNe : z ≠ y := by
    intro he
    exact actual_finite_ordinary_seam_dual_centers_ne t R hN v w j k hSide d
      (hy.trans ((congrArg klein he).symm.trans hz.symm))
  have hSz := (actual_finite_marked_cubic_corner_strict_in_out t R hN v ab hv d δ j y hy hS).2
    w k z hNe (by rw [hz]; exact right_mem_segment ℝ _ _)
  have hTy := (actual_finite_marked_cubic_corner_strict_in_out t R hN w ef hw d ε k z hz hHt).2
    v j y hNe.symm (by rw [hy]; exact right_mem_segment ℝ _ _)
  have hSj : (S • z).re < (S • y).re := (hSz.1 (.inl hSide)).2
  have hTk : (T • y).re < (T • z).re := (hTy.1 (.inr hSide)).2
  obtain ⟨_,hRed⟩ := actual_finite_ordinary_seam_marked_root_red_arc t R hN v w j k hSide d δ ε hS hT
  have hF (u : ℍ) (hu : klein u ∈ segment ℝ (klein y) (klein z)) :=
    hRed u (by rwa [hy,hz])
  refine ⟨hHs,hHt,hSj,hTk,?_⟩
  constructor
  · rw [finiteOrigin_root_red_chord_abscissa_image t R y z S (fun u hu => (hF u hu).1)]
    exact uIcc_of_ge hSj.le
  · rw [finiteOrigin_root_red_chord_abscissa_image t R y z T (fun u hu => (hF u hu).2.1)]
    exact uIcc_of_le hTk.le

end WP.V5.Brownian.BC
