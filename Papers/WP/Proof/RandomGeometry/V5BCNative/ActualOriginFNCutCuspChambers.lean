import Papers.WP.Proof.Local.DisjointCarriers.PrescribedNativeTuple
import Papers.WP.Proof.Local.CutTree.WallChambers
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspSeparation
import Papers.WP.Proof.Geometry.KleinVerticalSideTails

/-! The peripheral of an actual ideal cusp fixes the original cut chamber
which contains its whole sufficiently deep horoball. Its genuine ideal
pole belongs to the Klein closure of that same chamber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet WP.Geometry.RetainedSides

/-- The pole of a genuine deep cut-free horoball is off every lifted
wall. A wall through that pole would contain the vertical tail to it. -/
theorem actual_origin_cut_ideal_pole_off_lifted_walls (Γ : SurfaceGroup)
    {m : ℕ} (cut : Fin m → PSLAxis Γ) (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y)
    (hBall : ∀ z : ℍ, Y ≤ (P⁻¹ • z).im → z ∈ CutTree.cutOpen Γ cut)
    (L : LiftedWall Γ cut) :
    wallAffine Γ cut L (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) ≠ 0 := by
  intro hPole
  obtain ⟨u,_,hu⟩ := native_lifted_wall_isLine Γ cut L
  let z := u 0
  have hz : z ∈ L.val := hu.subset (mem_range_self (f := u) 0)
  let T := max Y (P⁻¹ • z).im
  have hT : 0 < T := hY.trans_le (le_max_left _ _)
  let w : ℍ := P • (⟨⟨(P⁻¹ • z).re,T⟩,hT⟩ : ℍ)
  have hW : (P⁻¹ • w).re = (P⁻¹ • z).re ∧ (P⁻¹ • w).im = T := by
    simp [w]
  have hOpen := hBall w (hW.2 ▸ le_max_left Y (P⁻¹ • z).im)
  have hSeg := (framed_vertical_tail_iff P z w).mpr
    ⟨hW.1,hW.2 ▸ le_max_right Y (P⁻¹ • z).im⟩
  rw [segment_eq_image_lineMap] at hSeg
  obtain ⟨t,_,ht⟩ := hSeg
  have hz₀ := (wallValue_eq_zero_iff Γ cut L z).mpr hz
  have hw₀ : wallValue Γ cut L w = 0 := by
    change wallAffine Γ cut L (klein w) = 0
    have hz₁ : wallAffine Γ cut L (klein z) = 0 := hz₀
    rw [←ht,ContinuousAffineMap.apply_lineMap,AffineMap.lineMap_apply_ring,hz₁,hPole]
    ring
  exact (mem_cutOpen_iff_wallValue Γ cut w).mp hOpen L hw₀

/-- A genuine nontrivial parabolic has a cut-free horoball in a fixed
lifted chamber, with the original ideal pole in its Klein closure. -/
theorem actual_origin_cut_parabolic_chamber (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {m : ℕ} (cut : Fin m → PSLAxis Γ)
    (d : l.group) (hd : d ≠ 1) (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hP : inFrame P d.val = unipotent q ∨ inFrame P d.val = -unipotent q) :
    ∃ (v : Vertex Γ cut) (Y : ℝ), 0 < Y ∧
      (∀ z : ℍ, Y ≤ (P⁻¹ • z).im → z ∈ CutTree.componentRegion Γ cut v) ∧
      l.equivalence d • v = v ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I ∈
        closure (klein '' CutTree.componentRegion Γ cut v) ∧
      (∀ L : LiftedWall Γ cut,
        wallAffine Γ cut L (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) ≠ 0) := by
  let F := MarkedCut.orderedCut l.group (prescribedNativeTuple Γ l cut)
  obtain ⟨e,he,_,hAvoid⟩ := exists_uniform_cut_cusp_depth l.group F
  let C := displacementRegion d.val e
  have hCut : C ⊆ CutTree.cutOpen Γ cut := by
    rw [←prescribedNativeTuple_cutOpen Γ l cut]
    exact hAvoid d hd
  let Y := actualHorocycleHeight q e + 1
  have hY₀ : 0 ≤ actualHorocycleHeight q e :=
    div_nonneg (abs_nonneg q) (mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr he.le))
  have hY : 0 < Y := by dsimp [Y]; linarith
  let z := framedHorocyclePoint P Y hY 0
  have hC (x : ℍ) (hx : Y ≤ (P⁻¹ • x).im) : x ∈ C := by
    apply (mem_displacementRegion_iff_actual_height P d.val q e he hP x).mpr
    exact lt_of_lt_of_le (lt_add_one _) hx
  have hzC : z ∈ C := hC z (by simp [z,framedHorocyclePoint_im])
  let p : CutTree.CutPoint Γ cut := ⟨z,hCut hzC⟩
  let v := ConnectedComponents.mk p
  have hAll : C ⊆ CutTree.componentRegion Γ cut v := by
    rw [componentRegion_eq_componentIn Γ cut v p rfl]
    have hPre := parabolic_displacement_preconnected P d.val q e hq he hP
    exact hPre.subset_connectedComponentIn hzC hCut
  refine ⟨v,Y,hY,fun x hx => hAll (hC x hx),?_,?_,?_⟩
  · apply (mem_componentStabilizer_iff Γ cut v (l.equivalence d)).mp
    apply mem_componentStabilizer_of_point Γ cut v (l.equivalence d) z (hAll hzC)
    apply hAll
    have heq : (l.equivalence d : PSL2) • z = d.val • z := by
      rw [←l.projects d]
      rfl
    rw [heq]
    change dist (d.val • z) (d.val • (d.val • z)) < 2*e
    rw [(isometry_smul ℍ d.val).dist_eq]
    exact hzC
  · apply closure_mono (s := klein '' {z : ℍ | Y ≤ (P⁻¹ • z).im})
      (image_mono fun x hx => hAll (hC x hx))
    exact pole_mem_actualClosedCuspCap P Y hY
  · exact actual_origin_cut_ideal_pole_off_lifted_walls Γ cut P Y hY (fun x hx => hCut (hC x hx))

end WP.V5.Brownian.BC
