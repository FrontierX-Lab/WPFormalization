import Papers.WP.Proof.Geometry.ConnectedThinCurve
import Papers.WP.Proof.Geometry.ParabolicNormalizer
import Papers.WP.Proof.Geometry.DirichletCompactLift
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.RegularExteriorTruncation
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.RegularBoundaryCircles
import Papers.WP.Proof.Local.ParabolicCut.CutRepresentatives

/-! An original closed geodesic meets the compact parabolic truncation, and a
bounded period bounds the distance along it to a representative of that truncation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.V5.Local WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover WP.V5.Local.Joint
open WP.V5.Stage1.FGCore

private theorem exists_axial_point_off_parabolic_thin
    (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ]
    (b : D) (hb : 2 < |Matrix.trace (b : SL(2, ℝ)).val|) :
    ∃ t : ℝ, OrbitSurface.projection D (hyperbolicAxis b hb t) ∉ parabolicThinPart D (1 / 8) := by
  let f : C(ℝ,ℍ) := ⟨hyperbolicAxis b hb,(isometry_hyperbolicAxis b hb).continuous⟩
  by_contra! h
  have hPar (t : ℝ) : ∃ d : D, d ≠ 1 ∧ |Matrix.trace (d : SL(2, ℝ)).val| = 2 ∧
      dist (f t) ((d : SL(2, ℝ)) • f t) < 1 / 2 := by
    obtain ⟨w,hw,d,hd,hTr,hDis⟩ := h t
    obtain ⟨c,hc⟩ := (OrbitSurface.projection_eq_iff D w (f t)).mp hw
    let e : D := c*d*c⁻¹
    have he : e ≠ 1 := by
      simpa only [map_one,MulAut.conj_apply,e] using (MulAut.conj c).injective.ne hd
    have heTr : |Matrix.trace (e : SL(2, ℝ)).val| = 2 := by
      change |Matrix.trace ((c : SL(2, ℝ)) * (d : SL(2, ℝ)) * (c : SL(2, ℝ))⁻¹).val| = 2
      rw [trace_conjugate]
      exact hTr
    refine ⟨e,he,heTr,?_⟩
    change (c : SL(2, ℝ)) • w = f t at hc
    rw [←hc]
    change dist ((c : SL(2, ℝ)) • w)
      (((c : SL(2, ℝ)) * (d : SL(2, ℝ)) * (c : SL(2, ℝ))⁻¹) •
        ((c : SL(2, ℝ)) • w)) < 1 / 2
    simp only [mul_smul,inv_smul_smul,(isometry_smul ℍ (c : SL(2, ℝ))).dist_eq]
    linarith
  obtain ⟨d,hd,hdTr,hdSmall⟩ := hPar 0
  have hP (t : ℝ) : f (t + translationLength (b : SL(2, ℝ))) =
      (b : SL(2, ℝ)) • f t := (hyperbolicAxis_translates b hb t).symm
  have hComm := commute_with_period_conjugate_of_thin_curve D f b
    (translationLength (b : SL(2, ℝ))) hP (fun t => by
      obtain ⟨a,ha,_,hA⟩ := hPar t
      exact ⟨a,ha,hA⟩) d hd hdSmall
  exact not_commute_conjugate_parabolic_hyperbolic D b d hb hdTr hd hComm

private theorem compact_original_core_cutoff
    (G : Subgroup PSL2) [DiscreteTopology G] [IsCancelSMul G ℍ]
    (l : SL2Lift G) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hfg : G.FG) (hnc : ¬IsCyclic G) :
    IsCompact (imageDomain l.group (coreDomain G) \ parabolicThinPart l.group (1 / 8)) := by
  obtain ⟨z,r,_,hK,_,hReg,hPath,_,hCharts⟩ :=
    original_compact_regular_subsurface G l hfg hnc
  let K := closedBall (OrbitSurface.projection l.group z) r
  have hCuffs := actual_compact_regular_frontier_has_simple_cuffs K hK hCharts
  exact original_core_compact_truncation_of_regular_boundary_cuffs G l hnc
    K hK hReg hPath hCharts hCuffs

/-- For a fixed faithful discrete noncyclic finitely generated group and a
fixed period bound, all points of its actual axial elements with bounded
period have representatives in one compact set upstairs. -/
theorem exists_compact_short_axis_representatives
    (G : Subgroup PSL2) [DiscreteTopology G] [IsCancelSMul G ℍ]
    (l : SL2Lift G) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hfg : G.FG) (hnc : ¬IsCyclic G) (B : ℝ) :
    ∃ K : Set ℍ, IsCompact K ∧
      ∀ (b : G) (z : ℍ), IsAxial (b : PSL2) → z ∈ axisSet (b : PSL2) →
        dist z ((b : PSL2) • z) ≤ B → ∃ d : G, (d : PSL2) • z ∈ K := by
  let D := l.group
  let T := imageDomain D (coreDomain G) \ parabolicThinPart D (1 / 8)
  let K := dirichletLift D UpperHalfPlane.I T
  have hK : IsCompact K := isCompact_dirichletLift D UpperHalfPlane.I T
    (compact_original_core_cutoff G l hfg hnc)
  refine ⟨cthickening B K,hK.cthickening,?_⟩
  intro b z hb hz hB
  let a := l.equivalence.symm b
  have ha : ((a : SL(2, ℝ)) : PSL2) = (b : PSL2) :=
    (l.projects a).trans (congrArg Subtype.val (l.equivalence.apply_symm_apply b))
  have hA : 2 < |Matrix.trace (a : SL(2, ℝ)).val| := (isAxial_mk_iff _).mp (ha.symm ▸ hb)
  let f := hyperbolicAxis a hA
  let L := translationLength (a : SL(2, ℝ))
  have hL : 0 < L := translationLength_pos a hA
  have hIso : Isometry f := isometry_hyperbolicAxis a hA
  have hf (t : ℝ) : (b : PSL2) • f t = f (t+L) := by
    rw [←ha]
    exact hyperbolicAxis_translates a hA t
  have hAxis := axisSet_eq_range (b : PSL2) f hIso L hL hf
  obtain ⟨s,hs⟩ : z ∈ range f := hAxis ▸ hz
  have hLB : L ≤ B := by
    rw [←hs,hf,hIso.dist_eq,Real.dist_eq] at hB
    rwa [show s-(s+L) = -L by ring,abs_neg,abs_of_pos hL] at hB
  obtain ⟨u,hu⟩ := exists_axial_point_off_parabolic_thin D a hA
  let j : ℤ := ⌊(s-u)/L⌋
  let v := u + (j:ℝ)*L
  have hjLo : (j : ℝ)*L ≤ s-u := (le_div_iff₀ hL).mp (Int.floor_le _)
  have hjHi : s-u < ((j:ℝ)+1)*L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)
  have hv0 : 0 ≤ s-v := by dsimp [v]; linarith
  have hv : dist z (f v) ≤ B := by
    rw [←hs,hIso.dist_eq,Real.dist_eq,abs_of_nonneg hv0]
    exact (show s-v ≤ L by dsimp [v]; nlinarith).trans hLB
  have hvT : OrbitSurface.projection D (f v) ∈ T := by
    refine ⟨⟨f v,axisSet_subset_core G b b.property hb (hAxis.symm ▸ mem_range_self v),rfl⟩,?_⟩
    have he := WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots.zpow_smul_axis
      (a : SL(2, ℝ)) f L (hyperbolicAxis_translates a hA) j u
    change (a : SL(2, ℝ)) ^ j • f u = f v at he
    rw [←he,←Subgroup.coe_zpow]
    change OrbitSurface.projection D ((a ^ j : D) • f u) ∉ _
    rwa [OrbitSurface.projection_smul]
  have hPr := projection_image_dirichletLift D UpperHalfPlane.I T
  obtain ⟨w,hw,heq⟩ := (show OrbitSurface.projection D (f v) ∈ OrbitSurface.projection D '' K
    from hPr.symm ▸ hvT)
  obtain ⟨d,hd⟩ := (OrbitSurface.projection_eq_iff D (f v) w).mp heq.symm
  refine ⟨l.equivalence d,?_⟩
  apply mem_cthickening_of_dist_le _ w B K hw
  rw [←l.projects d]
  change dist ((d : SL(2, ℝ)) • z) w ≤ B
  change (d : SL(2, ℝ)) • f v = w at hd
  rw [←hd,(isometry_smul ℍ (d : SL(2, ℝ))).dist_eq]
  exact hv

end WP.V5.Local.BorderedSource
