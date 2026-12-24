import Papers.WP.Proof.Geometry.ActualFermiWeakPullback.ActualCallerWeakPeriodicity
import Papers.WP.Proof.Geometry.HyperbolicSubgroupLoops

/-! A push-off of the literal old waist toward its actual cut component. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LeafNeighborhood

open Set Metric WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.FermiCollar
open scoped UpperHalfPlane MatrixGroups

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- An actual full inward waist push-off fits in every open neighborhood
of the old trace, and its lift keeps the precise original waist generator.
The pushed loop lies strictly in the same original cut chamber. -/
theorem moving_edge_waist_inward_push_off
    (F : Finset (Classes.Primitive Γ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (z : ℍ) (hz : z ∈ cutOpen Γ F)
    (c : Classes.Primitive Γ) (hc : c ∈ F) (δ : Γ)
    (hfrontier : axisLift Γ c δ ⊆ frontier (pieceDomain Γ F z))
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hWaist : Classes.trace Γ c ⊆ U) :
    ∃ (f : ClosedLoop (OrbitSurface Γ)) (L : C(unitInterval, ℍ)),
      OrbitSurface.projection Γ ∘ L = f.map ∧
      L 1 = (cutLiftGenerator Γ c δ : SL(2,ℝ)) • L 0 ∧
      f.trace ⊆ U ∩ ambientComponentImage Γ F z := by
  let e := actualCutLiftFermiChart Γ c δ
  let W := Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2))
  have hW : 0 < W := by
    exact Real.arsinh_pos_iff.mpr
      (one_div_pos.mpr (Real.sinh_pos_iff.mpr (half_pos (Classes.length_pos Γ c))))
  let V := (OrbitSurface.projection Γ ∘ e.symm) ⁻¹' U
  have hV : IsOpen V := hU.preimage ((OrbitSurface.continuous_projection Γ).comp e.symm.continuous)
  have hZero : ({0} : Set ℝ) ×ˢ Icc (0:ℝ) 1 ⊆ V := by
    rintro ⟨r,t⟩ ⟨hr,_⟩
    have hr' : r = 0 := mem_singleton_iff.mp hr
    subst r
    change OrbitSurface.projection Γ (e.symm (0,t)) ∈ U
    apply hWaist
    rw [←projection_axisLift Γ c δ]
    apply mem_image_of_mem
    apply (actualCutLiftFermiChart_zero_iff Γ c δ _).mp
    change (e (e.symm (0,t))).1 = 0
    rw [e.apply_symm_apply]
  obtain ⟨V₀,V₁,hV₀,_hV₁,h0,hI,hRect⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hV hZero
  obtain ⟨ε,hε,hεV⟩ := Metric.isOpen_iff.mp hV₀ 0 (h0 (mem_singleton _))
  let r := min (W/2) (ε/2)
  have hr : 0 < r := lt_min (half_pos hW) (half_pos hε)
  have hrW : r < W := (min_le_left _ _).trans_lt (half_lt_self hW)
  have hrε : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hBand : ∃ b : ℝ, |b| = r ∧ (∀ t : ℝ, e.symm (b,t) ∈ pieceDomain Γ F z) := by
    obtain hside | hside := actual_lift_boundary_inward_half Γ F hs hd c hc δ z hfrontier r hr hrW.le
    · exact ⟨r,abs_of_pos hr,fun t => hside.2 ⟨(r,t),⟨⟨hr.le,le_rfl⟩,mem_univ _⟩,rfl⟩⟩
    · exact ⟨-r,(abs_neg r).trans (abs_of_pos hr),fun t =>
        hside.2 ⟨(-r,t),⟨⟨le_rfl,neg_nonpos.mpr hr.le⟩,mem_univ _⟩,rfl⟩⟩
  obtain ⟨b,hb,hBand⟩ := hBand
  have hb0 : b ≠ 0 := by
    intro he
    rw [he,abs_zero] at hb
    exact hr.ne' hb.symm
  have hCut (t : ℝ) : e.symm (b,t) ∈ cutOpen Γ F := by
    change (actualCutLiftFermiChart Γ c δ).symm (b,t) ∈ _
    rw [actualCutLiftFermiChart_symm]
    exact (cutOpen_invariant Γ F δ _).mpr
      (actual_class_collar_side_mem_cutOpen Γ F hs hd c hc (b,t) (hb.trans_lt hrW) hb0)
  let L : C(unitInterval, ℍ) :=
    ⟨fun t => e.symm (b,t.val), e.symm.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩
  let η := cutLiftGenerator Γ c δ
  have hL : L 1 = (η : SL(2,ℝ)) • L 0 := by
    change e.symm (b,1) = (η : SL(2,ℝ)) • e.symm (b,0)
    simpa only [zero_add] using actualCutLiftFermiChart_symm_add_one Γ c δ (b,0)
  let f := SubgroupLoops.projectedLoop Γ L η hL
  refine ⟨f,L,rfl,hL,?_⟩
  rintro _ ⟨t,rfl⟩
  constructor
  · apply hRect
    refine ⟨hεV ?_,hI t.property⟩
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,hb] using hrε
  · apply mem_image_of_mem
    exact (pieceDomain_inter_cutOpen Γ F z hz).subset ⟨hBand t.val,hCut t.val⟩

end WP.V5.Stage1.LeafNeighborhood
