import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.RootKleinBall
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.RootFibreArea
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalWaistSides
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicSideArea
import Papers.WP.Proof.Geometry.ActualCylinderRelativeArea.ComponentClosure

/-! Balls centered in a closed cap are contained in the cap and the true
tube of its waist. The resulting area estimate is on the original quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.WordGraphBorel WP.V5.Local.ConformalWitness.ShortNetwork
open WP.V5.Local.ConformalWitness.Neighborhoods
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Stage1 WP.V5.Stage1.CylinderArea

private theorem closed_frontier_approached_from_outside_ball
    (C : Set ℍ) (hC : IsClosed C) (x y : ℍ)
    (hx : x ∉ C) (hy : y ∈ C) (r : ℝ) (hNear : dist x y < r) :
    ∃ z ∈ frontier C, dist x z < r := by
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq PSL2 UpperHalfPlane.I x
  let z₀ := g⁻¹ • y
  let f (t : unitInterval) := g • kleinSegment UpperHalfPlane.I z₀ t
  have h₀ : f 0 = x := by
    change g • kleinSegment UpperHalfPlane.I z₀ ⟨0,by norm_num⟩ = x
    rw [kleinSegment_zero,hg]
  have h₁ : f 1 = y := by
    change g • kleinSegment UpperHalfPlane.I z₀ ⟨1,by norm_num⟩ = y
    rw [kleinSegment_one]
    exact smul_inv_smul g y
  have hgD : dist UpperHalfPlane.I z₀ = dist x y := by
    rw [← (isometry_smul ℍ g).dist_eq, hg]
    exact congrArg (dist x) (smul_inv_smul g y)
  have hF : Continuous f := (isometry_smul ℍ g).continuous.comp
    ((continuous_kleinSegment UpperHalfPlane.I).comp (continuous_const.prodMk continuous_id))
  have hB (t : unitInterval) : dist x (f t) < r := by
    change dist x (g • kleinSegment UpperHalfPlane.I z₀ t) < r
    rw [← hg,(isometry_smul ℍ g).dist_eq]
    exact (kleinSegment_in_rootBall (dist x y) UpperHalfPlane.I z₀
      (by simp) hgD.le t).trans_lt hNear
  by_contra hn
  have hCover : range f ⊆ Cᶜ ∪ interior C := by
    rintro w ⟨t,rfl⟩
    by_cases ht : f t ∈ C
    · right
      by_contra hInt
      exact hn ⟨f t,⟨subset_closure ht,hInt⟩,hB t⟩
    · exact Or.inl ht
  have hDis : Disjoint Cᶜ (interior C) :=
    disjoint_left.mpr fun _ h₀ h₁ => h₀ (interior_subset h₁)
  have hSub := (isPreconnected_range hF).subset_left_of_subset_union hC.isOpen_compl
    isOpen_interior hDis hCover ⟨x,⟨0,h₀⟩,hx⟩
  exact (hSub ⟨1,h₁⟩) hy

/-- All balls with centers in a closed cap cost no more than the physical
cap area plus the tube of its actual primitive boundary. The cap may be
truncated at any subset of its lifted points. -/
theorem actual_cap_ball_neighborhood_area_le
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a : PSL2) (c : Classes.Primitive l.group)
    (hTrace : Classes.trace l.group c =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group '' axisSet a)
    (C E : Set ℍ) (hC : IsClosed C) (hFront : frontier C ⊆ translatedAxis Γ a) (hE : E ⊆ C)
    (r : ℝ) :
    let := nativeMetric Γ
    area Γ (⋃ z ∈ E, ball (projection Γ z) r) ≤
      area Γ (projection Γ '' C) + ENNReal.ofReal (2 * Classes.length l.group c * Real.sinh r) := by
  let := nativeMetric Γ
  let P := projection Γ '' C
  let T := nativeLiftIsometry Γ l '' Classes.trace l.group c
  have hT : T = projection Γ '' axisSet a := by
    dsimp only [T]
    rw [hTrace,image_image]
    exact congrArg (fun f : ℍ → OrbitSurface Γ => f '' axisSet a)
      (funext (nativeLift_projection Γ l))
  let U := ⋃ z ∈ E, ball (projection Γ z) r
  let V := {x | infDist x T ≤ r}
  have hUV : U ⊆ P ∪ V := by
    intro q hq
    obtain ⟨z,hz,hBall⟩ := mem_iUnion₂.mp hq
    by_cases hIn : q ∈ P
    · exact Or.inl hIn
    right
    obtain ⟨x,rfl⟩ := projection_surjective Γ q
    obtain ⟨g,hDist⟩ := orbit_minimum Γ z x
    have hNear : dist ((g : PSL2) • x) z < r := by
      rw [dist_comm, show dist z ((g : PSL2) • x) = orbitDistance Γ z x from hDist.symm, orbit_comm]
      exact hBall
    have hOut : (g : PSL2) • x ∉ C := by
      intro h
      exact hIn ⟨(g : PSL2) • x,h,projection_smul Γ g x⟩
    obtain ⟨w,hw,hWnear⟩ := closed_frontier_approached_from_outside_ball C hC _ z hOut (hE hz) r hNear
    have hWtrace : projection Γ w ∈ T := by
      rw [hT]
      obtain ⟨k,u,hu,rfl⟩ := mem_iUnion.mp (hFront hw)
      exact ⟨u,hu,(projection_smul Γ k u).symm⟩
    have hD : dist (projection Γ x) (projection Γ w) ≤ dist ((g : PSL2) • x) w := by
      rw [← projection_smul Γ g x]
      exact orbit_le_dist Γ ((g : PSL2) • x) w
    exact (infDist_le_dist_of_mem hWtrace).trans (hD.trans hWnear.le)
  change area Γ U ≤ area Γ P + _
  exact (measure_mono hUV).trans ((measure_union_le P V).trans
    (add_le_add le_rfl (original_root_fibre_waist_area_le Γ l c r)))

/-- The neighborhood area in the true side quotient is bounded by the
original open-side area plus the physical waist-tube area. Both terms
use the same waist and the same cap, including arbitrary cusp truncation. -/
theorem waist_side_retained_ball_neighborhood_area_le
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (lH : SL2Lift (Deck (waistSideGroup p)))
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hSimple : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (hSeparates : waistSeparates p) (t r : ℝ) :
    let H := waistSideGroup p
    let := nativeMetric H
    area H (⋃ z ∈ waistRetainedLift p t, ball (projection H z) r) ≤
      waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 +
        ENNReal.ofReal (2 * pslWaistLength p.val.1.2 * Real.sinh r) := by
  let Γ := p.val.1.1
  let H := waistSideGroup p
  let a := p.val.1.2
  let x := p.val.2
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
  let := CoherentLift.lift_discrete (Deck Γ) l
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := CoherentLift.lift_free (Deck Γ) l
  obtain ⟨c₀,hTrace₀,_,_,_⟩ := exists_SL_class_of_native_simple_waist Γ l a hp p.property.2.1 hSimple
  obtain ⟨y,hy,hOther⟩ := hSeparates
  have hy' : π y ∉ π '' axisSet a := by
    rw [← hTrace₀]
    exact (projection_avoids_original_trace_iff Γ l a c₀ hTrace₀ y).mpr hy
  have hSep : connectedComponentIn (π '' axisSet a)ᶜ (π x) ≠
      connectedComponentIn (π '' axisSet a)ᶜ (π y) := by
    intro he
    apply hOther
    apply (sameWaistSide_iff_original_component Γ l a hp.1 p.property.2.1 x y).mpr
    rw [he]
    exact mem_connectedComponentIn hy'
  obtain ⟨q,hq,_,_,hPrim,hS,hLen,_,_,hSide,hGroup,_⟩ :=
    native_separating_waist_reconstructed_in_subgroup p l hp hSimple (π y) hy' hSep H
      (waistSideStabilizer_le p) le_rfl
  let lQ : SL2Lift (Deck q.val.1.1) := hq.symm ▸ lH
  have hPrimQ : IsPrimitiveIn q.val.1.1.val.group q.val.1.2 := by rw [hq]; exact hPrim
  have hSimpleQ : hasSimpleWaistTrace q.val.1.1 q.val.1.2 := by rw [hq]; exact hS
  have hAx : IsAxial q.val.1.2 := q.property.2.1
  let := CoherentLift.lift_discrete (Deck H) lH
  let := CoherentLift.native_free_of_torsionFree (Deck H) H.property.2
  let := CoherentLift.lift_free (Deck H) lH
  let := nativeMetric H
  obtain ⟨c,hTrace,_,hL,_⟩ := exists_SL_class_of_native_simple_waist H lH q.val.1.2 hPrim hAx hS
  let W := waistLiftSide p
  let C := closure W
  let T := nativeLiftIsometry H lH '' Classes.trace lH.group c
  have hT : T = projection H '' axisSet q.val.1.2 := by
    dsimp only [T]
    rw [hTrace,image_image]
    exact congrArg (fun f : ℍ → OrbitSurface H => f '' axisSet q.val.1.2)
      (funext (nativeLift_projection H lH))
  have hNull : area H T = 0 := by
    apply le_antisymm _ bot_le
    have hTube := original_root_fibre_waist_area_le H lH c 0
    simp only [Real.sinh_zero,mul_zero,ENNReal.ofReal_zero] at hTube
    exact (measure_mono (fun z hz => (infDist_zero_of_mem hz).le)).trans hTube
  have hOpen : projection H '' W = waistOpenSide H q.val.1.2 q.val.2 := by
    have hIff (z : ℍ) := sameWaistSide_iff_native_component H lH q.val.1.2 hPrim.1 hAx q.val.2 z
    have hComp :
        W = connectedComponentIn (translatedAxis H q.val.1.2)ᶜ q.val.2 := by
      rw [show W = waistLiftSide q from hSide.symm, waistLiftSide, hq]
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      apply (hIff w).mp
      refine ⟨1,H.val.group.one_mem,?_⟩
      rw [one_smul,clearWaistChord_iff_lift_component H q.val.1.2 hAx]
      exact hComp ▸ hw
    · intro hz
      obtain ⟨w,rfl⟩ := projection_surjective H z
      obtain ⟨g,hg,hh⟩ := (hIff w).mpr hz
      have hW : g • w ∈ W := by
        rw [hComp]
        exact (clearWaistChord_iff_lift_component H q.val.1.2 hAx _ _).mp hh
      exact ⟨g • w,hW,projection_smul H ⟨g,hg⟩ w⟩
  have hSub : projection H '' C ⊆ projection H '' W ∪ T := by
    rintro _ ⟨z,hz,rfl⟩
    by_cases hzT : z ∈ translatedAxis H q.val.1.2
    · right
      rw [hT]
      obtain ⟨b,w,hw,rfl⟩ := mem_iUnion.mp hzT
      exact ⟨w,hw,(projection_smul H b w).symm⟩
    · left
      have hW : W = connectedComponentIn (translatedAxis H q.val.1.2)ᶜ q.val.2 := by
        rw [show W = waistLiftSide q from hSide.symm,waistLiftSide,hq]
      exact ⟨z, hW.symm ▸ closure_connectedComponentIn_inter_subset _ _
        ⟨by simpa only [C,hW] using hz,hzT⟩,rfl⟩
  have hMass : area H (projection H '' C) ≤ waistOpenSideArea Γ a x := by
    calc
      _ ≤ area H (projection H '' W ∪ T) := measure_mono hSub
      _ ≤ area H (projection H '' W) + area H T := measure_union_le _ _
      _ = _ := by
        rw [hNull,add_zero,hOpen,← waistOpenSideArea_eq_area H lH _ hPrim.1 hAx]
        have hEq := waistOpenSideArea_eq_of_shared_side q p lQ l hSide hGroup
        rw [hq] at hEq
        exact hEq
  have hFront := (native_waistLift_closed_geometry q lQ hPrimQ hSimpleQ).2
  rw [hSide,hq] at hFront
  have hArea := actual_cap_ball_neighborhood_area_le H lH q.val.1.2 c hTrace C (waistRetainedLift p t)
    isClosed_closure hFront Set.sdiff_subset r
  change area H (⋃ z ∈ waistRetainedLift p t, ball (projection H z) r) ≤ _
  rw [hL,hLen] at hArea
  exact hArea.trans (add_le_add hMass le_rfl)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
