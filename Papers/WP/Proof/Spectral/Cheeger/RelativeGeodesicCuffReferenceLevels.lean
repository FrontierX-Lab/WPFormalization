import Papers.WP.Proof.Geometry.ActualFiniteCutQuotientSurface
import Papers.WP.Proof.Geometry.ActualConvexBoundaryPrimitiveClasses
import Papers.WP.Proof.Geometry.ActualCallerCutHalf.ActualLiftedCallerHalf
import Papers.WP.Proof.Geometry.ActualSimpleCollarEmbedding
import Papers.WP.Proof.Geometry.HyperbolicLoopStraightening

/-! A primitive class excluded from the original interior wall set because
its axis lies in the actual frontier is precisely an original physical
cut-lift class, with the original child deck generator. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

namespace WP.Spectral.RelativeGeodesic

/-- A specified original positive primitive frontier class is represented
by one original multicurve lift in the same actual child component. -/
theorem exists_original_cuff_lift_of_frontier_primitive
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (p : Classes.Primitive (pieceGroup Δ F z))
    (hp : Classes.trace (pieceGroup Δ F z) p ⊆ frontier (imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z))) :
    ∃ (c : Classes.Primitive Δ) (hc : c ∈ F) (δ : Δ)
      (hAxis : axisLift Δ c δ ⊆ frontier (pieceDomain Δ F z)),
      p = originalBoundaryPrimitive Δ F hs hd z hz c hc δ hAxis := by
  let Γ := pieceGroup Δ F z
  let C := pieceDomain Δ F z
  let u := Classes.representative Γ p
  have hFront : range u.axis ⊆ frontier C := by
    intro x hx
    rw [← preimage_frontier Γ C (pieceDomain_invariant Δ F z)]
    exact hp ⟨x,hx,rfl⟩
  have hx := hFront (mem_range_self (f := u.axis) 0)
  have hCut := pieceDomain_frontier_subset_cut Δ F z hz hx
  obtain ⟨L,hL⟩ := mem_iUnion.mp ((upstairsCut_eq_union Δ F).subset hCut)
  obtain ⟨hLF,hxL⟩ := mem_iUnion.mp hL
  obtain ⟨c,hc,δ,rfl⟩ := hLF
  have hAxis := cut_lift_whole_frontier Δ F hs hd z hz c hc δ (u.axis 0) hxL hx
  let v := cutLiftPrimitiveAxis Δ F hs hd z hz c hc δ hAxis
  have hRange : range v.axis = axisLift Δ c δ := cutLiftAxis_range Δ c δ
  have hClass := boundary_axes_same_class Γ C (pieceDomain_invariant Δ F z)
    (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) u v hFront
    (hRange.symm ▸ hAxis) ⟨OrbitSurface.projection Γ (u.axis 0),
      ⟨u.axis 0,mem_range_self 0,rfl⟩,⟨u.axis 0,hRange.symm ▸ hxL,rfl⟩⟩
  exact ⟨c,hc,δ,hAxis,(Classes.class_representative Γ p).symm.trans hClass⟩

end WP.Spectral.RelativeGeodesic

/-! An arbitrarily narrow strip on the actual inward side of an original
physical cuff lies inside the original open cut and avoids the compact
family of original curves. Angular normalization is by the actual child
deck generator, with no alteration of the given cuff lift. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain FreeLoops
open WP.V5.Stage1.FermiCollar WP.External.ShortLoopStraighteningGeometry
open Axial Axial.Classification Axial.CyclicCoordinates WP.Geometry.HyperbolicCollar

namespace WP.Spectral.RelativeGeodesic

private theorem actual_cut_cuff_chart_zpow (Δ : Subgroup SL(2,ℝ)) [IsCancelSMul Δ ℍ]
    (c : Classes.Primitive Δ) (δ : Δ) (n : ℤ) (x : ℍ) :
    let e := actualCutLiftFermiChart Δ c δ
    e ((cutLiftGenerator Δ c δ : SL(2,ℝ))^n • x) = ((e x).1,(e x).2+(n:ℝ)) := by
  let u := Classes.representative Δ c
  let γ := (deckEquiv Δ).symm u.deck
  have hDeck : u.deck = deckEquiv Δ γ := ((deckEquiv Δ).apply_symm_apply u.deck).symm
  have hγ := representedAxis_hyperbolic Δ u γ hDeck
  change axialFermiChart γ hγ ((δ : SL(2,ℝ))⁻¹ •
      (((δ : SL(2,ℝ)) * (γ : SL(2,ℝ)) * (δ : SL(2,ℝ))⁻¹)^n • x)) =
    ((axialFermiChart γ hγ ((δ : SL(2,ℝ))⁻¹ • x)).1,
     (axialFermiChart γ hγ ((δ : SL(2,ℝ))⁻¹ • x)).2+(n:ℝ))
  rw [conj_zpow]
  simp only [mul_smul,inv_smul_smul]
  exact axialFermiChart_zpow γ hγ n ((δ : SL(2,ℝ))⁻¹ • x)

private theorem project_cuff_angle_fract
    (Δ : Subgroup SL(2,ℝ)) [IsCancelSMul Δ ℍ]
    (Γ : Subgroup SL(2,ℝ)) (c : Classes.Primitive Δ) (δ : Δ)
    (hDeck : (cutLiftGenerator Δ c δ : SL(2,ℝ)) ∈ Γ) (r t : ℝ) :
    let e := actualCutLiftFermiChart Δ c δ
    OrbitSurface.projection Γ (e.symm (r,Int.fract t)) = OrbitSurface.projection Γ (e.symm (r,t)) := by
  let e := actualCutLiftFermiChart Δ c δ
  let γ : Γ := ⟨cutLiftGenerator Δ c δ,hDeck⟩
  have hShift : ((γ ^ Int.floor t : Γ) : SL(2,ℝ)) • e.symm (r,Int.fract t) = e.symm (r,t) := by
    apply e.injective
    rw [Subgroup.coe_zpow,show (γ : SL(2,ℝ)) = cutLiftGenerator Δ c δ from rfl,
      actual_cut_cuff_chart_zpow,e.apply_symm_apply,e.apply_symm_apply,Int.fract_add_floor]
  change OrbitSurface.projection Γ (e.symm (r, Int.fract t)) = OrbitSurface.projection Γ (e.symm (r, t))
  exact (OrbitSurface.projection_smul Γ (γ ^ Int.floor t) (e.symm (r, Int.fract t))).symm.trans
    (congrArg (OrbitSurface.projection Γ) hShift)

private theorem simple_original_primitive_cuff_level
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (c : Classes.Primitive Δ)
    (hSimple : InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (r : ℝ) (hr : |r| < Real.arsinh (1 / Real.sinh (Classes.length Δ c / 2))) :
    InjOn (fun t : ℝ => OrbitSurface.projection Δ ((actualPrimitiveFermiChart Δ c).symm (r,t))) (Ico 0 1) := by
  let u := Classes.representative Δ c
  let γ := (deckEquiv Δ).symm u.deck
  have hDeck : u.deck = deckEquiv Δ γ := ((deckEquiv Δ).apply_symm_apply u.deck).symm
  have hγ := representedAxis_hyperbolic Δ u γ hDeck
  have hPeriod := representedAxis_period_eq Δ u γ hDeck
  let e := axialFermiChart γ hγ
  let K := Subgroup.zpowers (γ : SL(2,ℝ))
  let : DiscreteTopology K := cyclic_discreteTopology γ hγ
  let : IsCancelSMul K ℍ := cyclic_isCancelSMul γ hγ
  have hCollar := simple_lift_cyclicInclusion_injOn Δ (FreeLoops.primitiveLoop Δ u)
    (primitiveLoop_simple_of_period_inj Δ u hSimple) (primitiveLift Δ u)
    (fun _ => rfl) γ (primitiveLift_endpoints Δ u) hγ
  have hTube (a : ℝ) : OrbitSurface.projection K (e.symm (r,a)) ∈
      cyclicTube γ hγ (Real.arsinh (1 / Real.sinh (translationLength γ / 2))) := by
    change infDist _ _ < _
    rw [actual_cyclic_distance_Fermi, e.apply_symm_apply, ← hPeriod]
    exact hr
  intro a ha b hb he
  have hK : OrbitSurface.projection K (e.symm (r,a)) = OrbitSurface.projection K (e.symm (r,b)) :=
    hCollar (hTube a) (hTube b) he
  obtain ⟨d,hd⟩ := (OrbitSurface.projection_eq_iff K _ _).mp hK
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp d.property
  change (d : SL(2,ℝ)) • e.symm (r,a) = e.symm (r,b) at hd
  rw [← hn] at hd
  have hAngle : a+(n:ℝ)=b := by
    have h := congrArg (fun x : ℍ => (e x).2) hd
    simpa only [e,axialFermiChart_zpow,Homeomorph.apply_symm_apply] using h
  have hLo : (-1:ℝ) < n := by linarith [ha.2,hb.1]
  have hHi : (n:ℝ) < 1 := by linarith [ha.1,hb.2]
  have hLo' : (-1:ℤ) < n := by exact_mod_cast hLo
  have hHi' : n < (1:ℤ) := by exact_mod_cast hHi
  have h0 : n=0 := by omega
  simpa only [h0,Int.cast_zero,add_zero] using hAngle

/-- An inward half of every original cuff admits all sufficiently small
nonzero radial levels disjoint from a prescribed compact interior family. -/
theorem exists_actual_cuff_target_strip_avoiding_compact
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (c : Classes.Primitive Δ) (hc : c ∈ F) (δ : Δ)
    (hAxis : axisLift Δ c δ ⊆ frontier (pieceDomain Δ F z))
    (K : Set (OrbitSurface (pieceGroup Δ F z))) (hK : IsCompact K)
    (hKInside : K ⊆ interior (imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z)))
    (width : ℝ) (hWidth : 0 < width)
    (hStandard : width ≤ Real.arsinh (1 / Real.sinh (Classes.length Δ c / 2))) :
    let e := actualCutLiftFermiChart Δ c δ
    let π := OrbitSurface.projection (pieceGroup Δ F z)
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ width ∧
      ((∀ r ∈ Ioo 0 ε, ∀ t : ℝ, e.symm (r,t) ∈ cutComponent Δ F z ∧
          π (e.symm (r,t)) ∉ K) ∨
       (∀ r ∈ Ioo (-ε) 0, ∀ t : ℝ, e.symm (r,t) ∈ cutComponent Δ F z ∧
          π (e.symm (r,t)) ∉ K)) := by
  let Γ := pieceGroup Δ F z
  let C := pieceDomain Δ F z
  let e := actualCutLiftFermiChart Δ c δ
  let π := OrbitSurface.projection Γ
  let U : Set (ℝ × ℝ) := (π ∘ e.symm) ⁻¹' Kᶜ
  have hU : IsOpen U := hK.isClosed.isOpen_compl.preimage
    ((OrbitSurface.continuous_projection Γ).comp e.symm.continuous)
  have hBase : ({0} : Set ℝ) ×ˢ Icc (0:ℝ) 1 ⊆ U := by
    rintro ⟨r,t⟩ ⟨hr,_⟩
    change r ∈ ({0} : Set ℝ) at hr
    have hr' : r = 0 := mem_singleton_iff.mp hr
    subst r
    have hOn := (actualCutLiftFermiChart_zero_iff Δ c δ (e.symm (0,t))).mp
      (by change (e (e.symm (0,t))).1 = 0; rw [e.apply_symm_apply])
    have hFront : π (e.symm (0,t)) ∈ frontier (imageDomain Γ C) := by
      change e.symm (0,t) ∈ π ⁻¹' frontier (imageDomain Γ C)
      rw [preimage_frontier Γ C (pieceDomain_invariant Δ F z)]
      exact hAxis hOn
    exact fun hm => hFront.2 (hKInside hm)
  obtain ⟨V,W,hV,_,hZero,hAngular,hTube⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:ℝ))) isCompact_Icc hU hBase
  obtain ⟨a,ha,hBall⟩ := Metric.isOpen_iff.mp hV 0 (hZero (mem_singleton 0))
  let ε := min a width
  have hε : 0 < ε := lt_min ha hWidth
  have hεwidth : ε ≤ width := min_le_right _ _
  have hAvoid (r t : ℝ) (hr : |r| < ε) : π (e.symm (r,t)) ∉ K := by
    have hrV : r ∈ V := hBall (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact hr.trans_le (min_le_left _ _))
    have htW : Int.fract t ∈ W := hAngular ⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩
    have hNormalized : π (e.symm (r,Int.fract t)) ∉ K := hTube ⟨hrV,htW⟩
    have he := project_cuff_angle_fract Δ Γ c δ
      (cutLiftGenerator_mem_pieceGroup Δ F hs hd z hz c hc δ hAxis) r t
    change π (e.symm (r, Int.fract t)) = π (e.symm (r, t)) at he
    exact he ▸ hNormalized
  have hOpenCut (p : ℝ × ℝ) (hp : |p.1| < width) (h0 : p.1 ≠ 0) :
      e.symm p ∈ cutOpen Δ F := by
    rw [actualCutLiftFermiChart_symm]
    exact (cutOpen_invariant Δ F δ _).mpr
      (actual_class_collar_side_mem_cutOpen Δ F hs hd c hc p (hp.trans_le hStandard) h0)
  refine ⟨ε,hε,hεwidth,?_⟩
  rcases actual_lift_boundary_inward_half Δ F hs hd c hc δ z hAxis width hWidth hStandard with
    ⟨_,hInside⟩ | ⟨_,hInside⟩
  · left
    intro r hr t
    have hRad : |r| < ε := by simpa only [abs_of_pos hr.1] using hr.2
    refine ⟨?_,hAvoid r t hRad⟩
    rw [← pieceDomain_inter_cutOpen Δ F z hz]
    exact ⟨hInside ⟨(r,t),⟨⟨hr.1.le,hr.2.le.trans hεwidth⟩,mem_univ t⟩,rfl⟩,
      hOpenCut (r,t) (hRad.trans_le hεwidth) hr.1.ne'⟩
  · right
    intro r hr t
    have hRad : |r| < ε := by rw [abs_of_neg hr.2]; linarith [hr.1]
    have hLo : -width ≤ r := (neg_le_neg hεwidth).trans hr.1.le
    refine ⟨?_,hAvoid r t hRad⟩
    rw [← pieceDomain_inter_cutOpen Δ F z hz]
    exact ⟨hInside ⟨(r,t),⟨⟨hLo,hr.2.le⟩,mem_univ t⟩,rfl⟩,
      hOpenCut (r,t) (hRad.trans_le hεwidth) hr.2.ne⟩

/-- A level in the actual original cuff cylinder is simple in the
original child quotient, and its literal lifted period uses the original
generator of the chosen cuff lift. -/
theorem exists_simple_actual_cuff_level
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (c : Classes.Primitive Δ) (hc : c ∈ F) (δ : Δ)
    (hAxis : axisLift Δ c δ ⊆ frontier (pieceDomain Δ F z))
    (r : ℝ) (hr : |r| < Real.arsinh (1 / Real.sinh (Classes.length Δ c / 2))) :
    let Γ := pieceGroup Δ F z
    let e := actualCutLiftFermiChart Δ c δ
    ∃ g : ClosedLoop (OrbitSurface Γ), g.Simple ∧
      (∀ t : unitInterval, g.map t = OrbitSurface.projection Γ (e.symm (r,(t:ℝ)))) ∧
      e.symm (r,1)=(cutLiftGenerator Δ c δ : SL(2,ℝ)) • e.symm (r,0) := by
  let Γ := pieceGroup Δ F z
  let e := actualCutLiftFermiChart Δ c δ
  let π := OrbitSurface.projection Γ
  let γ : Γ := ⟨cutLiftGenerator Δ c δ,cutLiftGenerator_mem_pieceGroup Δ F hs hd z hz c hc δ hAxis⟩
  have hStep : e.symm (r,1) = (γ : SL(2,ℝ)) • e.symm (r,0) := by
    apply e.injective
    change e (e.symm (r,1)) = e ((cutLiftGenerator Δ c δ : SL(2,ℝ)) • e.symm (r,0))
    have he := actual_cut_cuff_chart_zpow Δ c δ (1:ℤ) (e.symm (r,0))
    simpa only [zpow_one,e,Homeomorph.apply_symm_apply,Int.cast_one,zero_add] using he.symm
  let Q : C(unitInterval,OrbitSurface Γ) := ⟨fun t => π (e.symm (r,(t:ℝ))),
    (OrbitSurface.continuous_projection Γ).comp (e.symm.continuous.comp
      (continuous_const.prodMk continuous_subtype_val))⟩
  let g : ClosedLoop (OrbitSurface Γ) := ⟨Q,by
    change π (e.symm (r,0)) = π (e.symm (r,1))
    rw [hStep]
    exact (OrbitSurface.projection_smul Γ γ (e.symm (r,0))).symm⟩
  refine ⟨g,?_,fun _ => rfl,hStep⟩
  intro a ha b hb hab
  change π (e.symm (r,(a:ℝ))) = π (e.symm (r,(b:ℝ))) at hab
  have hAmbient := congrArg (ambientMap Δ F z) hab
  rw [ambientMap_project,ambientMap_project,actualCutLiftFermiChart_symm,actualCutLiftFermiChart_symm] at hAmbient
  have hProj (t : ℝ) : OrbitSurface.projection Δ
      ((δ : SL(2,ℝ)) • (actualPrimitiveFermiChart Δ c).symm (r,t)) =
      OrbitSurface.projection Δ ((actualPrimitiveFermiChart Δ c).symm (r,t)) :=
    OrbitSurface.projection_smul Δ δ _
  rw [hProj,hProj] at hAmbient
  exact Subtype.ext (simple_original_primitive_cuff_level Δ c (hs c hc) r hr
    ⟨a.property.1,ha.2⟩ ⟨b.property.1,hb.2⟩ hAmbient)

end WP.Spectral.RelativeGeodesic
