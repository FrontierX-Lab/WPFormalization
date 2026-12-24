import Papers.WP.Proof.Geometry.ActualFirstExteriorArcEndpoints.ClosestFoot
import Papers.WP.Proof.Geometry.ActualFiniteCutSideStabilizer

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FirstExteriorArc
open Set Metric WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open ConvexDomain Axial WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- A full genuine geodesic that leaves an actual smooth cut frontier in
positive time enters the SAME actual core in some negative time. The half-plane
germ is supplied by the actual cut arrangement, not a wanted collar field. -/
lemma actual_frontier_negative_entry (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (C : ActualCutComponent Δ F) (a : ℝ → ℍ) (ha : Isometry a)
    (ℓ : ℝ) (hℓ : 0<ℓ) (hx : a 0∈frontier (componentClosure Δ F C))
    (havoid : ∀ t∈Ioo 0 ℓ,a t∉componentClosure Δ F C) :
    ∃ ε : ℝ,0<ε ∧ ε<ℓ ∧ a (-ε)∈componentClosure Δ F C := by
  obtain ⟨w,hw,hC⟩ := C.property
  have hxF : a 0∈frontier (pieceDomain Δ F w) := by
    simpa only [componentClosure,hC,pieceDomain] using hx
  obtain ⟨c,γ,r,_hc,hr,hline,_hneg,hgerm⟩ := pieceDomain_full_halfplane_germ Δ F hs hd w hw (a 0) hxF
  let f := centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c γ)) (klein w)
  have hf0 : f (klein (a 0))=0 := (centerOrientedAffine_zero _ _ _).mpr
    ((boundaryAxisAffine_zero_iff _ _).mpr hline)
  have hcont : ContinuousAt (fun t : ℝ => klein (a t)) 0 :=
    (continuous_klein.comp ha.continuous).continuousAt
  obtain ⟨d,hd0,hδ⟩ := (Metric.continuousAt_iff.mp hcont) r hr
  let ε := min (d/2) (ℓ/2)
  have hε : 0<ε := lt_min (by positivity) (by positivity)
  have hεd : ε<d := (min_le_left _ _).trans_lt (half_lt_self hd0)
  have hεℓ : ε<ℓ := (min_le_right _ _).trans_lt (half_lt_self hℓ)
  have hpB : klein (a ε)∈ball (klein (a 0)) r := hδ (by
    rw [Real.dist_eq,sub_zero,abs_of_pos hε]
    exact hεd)
  have hmB : klein (a (-ε))∈ball (klein (a 0)) r := hδ (by
    rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos hε]
    exact hεd)
  have hfp : 0<f (klein (a ε)) := by
    by_contra hn
    have hin := (hgerm (klein (a ε)) hpB).2.mpr (le_of_not_gt hn)
    obtain ⟨v,hv,he⟩ := hin
    have hav := havoid ε ⟨hε,hεℓ⟩
    apply hav
    change a ε∈closure C.val
    rw [hC]
    exact klein_injective he ▸ hv
  have hmid : klein (a 0)∈openSegment ℝ (klein (a (-ε))) (klein (a ε)) := by
    have hseg := metric_between_mem_klein_segment (a (-ε)) (a ε) (a 0)
      (isometric_triangle_eq a ha (-ε) 0 ε (by
        rw [uIcc_of_le (by linarith : -ε≤ε)]
        exact ⟨by linarith,hε.le⟩))
    apply mem_openSegment_of_ne_left_right _ _ hseg
    · intro he
      have hh := ha.injective (klein_injective he)
      linarith
    · intro he
      have hh := ha.injective (klein_injective he)
      exact hε.ne' hh
  obtain ⟨α,β,hα,hβ,hsum,hpoint⟩ := hmid
  have hcombo := Convex.combo_affine_apply (f:=f.toAffineMap)
    (x:=klein (a (-ε))) (y:=klein (a ε)) hsum
  change f (α • klein (a (-ε))+β • klein (a ε))=
    α*f (klein (a (-ε)))+β*f (klein (a ε)) at hcombo
  have hh := congrArg f hpoint
  rw [hcombo,hf0] at hh
  have hfm : f (klein (a (-ε)))<0 := by
    by_contra hn
    have hnonneg := mul_nonneg hα.le (le_of_not_gt hn)
    have hpos := mul_pos hβ hfp
    linarith
  have hin := (hgerm (klein (a (-ε))) hmB).2.mpr hfm.le
  obtain ⟨v,hv,he⟩ := hin
  refine ⟨ε,hε,hεℓ,?_⟩
  change a (-ε)∈closure C.val
  rw [hC]
  exact klein_injective he ▸ hv

end WP.V5.Stage1.FirstExteriorArc
