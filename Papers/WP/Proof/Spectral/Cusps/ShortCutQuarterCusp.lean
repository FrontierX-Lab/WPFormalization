import Papers.WP.Proof.Geometry.ActualFiniteCutCuspArea
import Papers.WP.Proof.Geometry.ActualShortCollarSelection.ThinSeparation

/-! The whole original cusp subtail of area 1/4 lies inside each short
original cut piece to which its actual primitive parabolic belongs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.ShortCollarSelection WP.Geometry.HyperbolicCompactCore

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

omit [DiscreteTopology Δ] in
private theorem trace_mem_short_displacement_image (q : Classes.Primitive Δ)
    (hq : Classes.length Δ q < 1 / 2) :
    Classes.trace Δ q ⊆ OrbitSurface.projection Δ ''
      {x : ℍ | dist x ((classDeck Δ q : SL(2,ℝ)) • x) < 1 / 2} := by
  rintro p ⟨x,⟨t,rfl⟩,rfl⟩
  let a := Classes.representative Δ q
  refine ⟨a.axis t,?_,rfl⟩
  have he : (classDeck Δ q : SL(2,ℝ)) • a.axis t = a.axis (t + a.period) := by
    have ha := a.translates t
    change (deckEquiv Δ (classDeck Δ q)).val (a.axis t) = _
    rwa [classDeck,MulEquiv.apply_symm_apply]
  change dist (a.axis t) ((classDeck Δ q : SL(2,ℝ)) • a.axis t) < 1 / 2
  rw [he,a.isometry.dist_eq,Real.dist_eq,show t - (t + a.period) = -a.period by ring,
    abs_neg,abs_of_pos a.period_pos]
  exact hq

include hz in
/-- The cusp tail at every ordinary thin depth is entirely in the same
actual open component when all original cut waists have length below 1/2. -/
theorem finiteCut_cusp_region_inside_of_short_cut
    (hShort : ∀ q ∈ F, Classes.length Δ q < 1 / 2)
    (e : ℝ) (he : 0 < e) (hThin : e ≤ 1/4) (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    cuspClassRegionAt (pieceGroup Δ F z) e c ⊆ componentOrbitImage Δ F z := by
  let Γ := pieceGroup Δ F z
  let γ := cuspClassPrimitive Γ c
  let β : Δ := ⟨(γ.val : SL(2,ℝ)),pieceGroup_le Δ F z γ.val.property⟩
  have hβ : β ≠ 1 := by
    intro h
    exact γ.property.1 (Subtype.ext (congrArg (fun a : Δ => a.val) h))
  have hDis : displacementRegion γ.val e ⊆ cutOpen Δ F := by
    intro x hx hn
    change OrbitSurface.projection Δ x ∈ cutTrace Δ F at hn
    obtain ⟨q,hq,hTrace⟩ := hn
    have hContain := trace_mem_short_displacement_image Δ q (hShort q hq) hTrace
    have hCusp : OrbitSurface.projection Δ x ∈ cuspRegion Δ e β := ⟨x,hx,rfl⟩
    exact (disjoint_left.mp (projected_hyperbolic_cusp_disjoint Δ (classDeck Δ q) β
      (classDeck_hyperbolic Δ q) γ.property.2.1 hβ e hThin)) hContain hCusp
  obtain ⟨x,hx,hsmall⟩ := exists_small_parabolic_displacement_in_convex Γ (cutComponent Δ F z)
    (pieceComponent_invariant Δ F z) (cutComponent_geodesicallyConvex Δ F z) z
    (mem_cutComponent Δ F z hz) γ.val γ.property.1 γ.property.2.1 (2*e) (by positivity)
  have hReg : x ∈ displacementRegion γ.val e := hsmall
  have hConnected := parabolic_displacement_preconnected (cuspClassFrame Γ c) γ.val (cuspClassShift Γ c) e
    (cuspClassShift_ne_zero Γ c) he (cuspClassFrame_form Γ c)
  have hPut := hConnected.subset_connectedComponentIn hReg hDis
  have hSubset : displacementRegion γ.val e ⊆ cutComponent Δ F z := hPut.trans (by
    change cutComponent Δ F x ⊆ cutComponent Δ F z
    rw [← cutComponent_eq_of_mem Δ F z x hx])
  rw [cuspClassRegionAt_representative]
  exact image_mono hSubset

lemma quarterCuspDepth_pos_le : 0 < Real.arsinh (1/8) ∧ Real.arsinh (1/8) ≤ 1/4 := by
  let e := Real.arsinh (1/8)
  have he : 0 < e := Real.arsinh_pos_iff.mpr (by norm_num)
  have he' : e ≤ 1/4 := by
    apply Real.sinh_strictMono.le_iff_le.mp
    change Real.sinh (Real.arsinh (1/8)) ≤ Real.sinh (1/4)
    rw [Real.sinh_arsinh,Real.sinh_eq]
    have h₁ := Real.add_one_le_exp (1/4 : ℝ)
    have h₂ := Real.exp_le_one_iff.mpr (show -(1/4:ℝ) ≤ 0 by norm_num)
    linarith
  exact ⟨he, he'⟩

/-- The actual embedded original cusp subtail used in (14.15) has its exact
physical area 1/4, with the same intrinsic area measure as the cut piece. -/
theorem finiteCut_quarter_cusp_area_of_short_cut
    (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (hShort : ∀ q ∈ F, Classes.length Δ q < 1 / 2)
    (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    let e := Real.arsinh (1/8)
    let H : Set (finiteCutQuotientSurface Δ hf F hs hd z hz).Point :=
      Subtype.val ⁻¹' cuspClassRegionAt (pieceGroup Δ F z) e c
    MeasurableSet H ∧ (finiteCutQuotientSurface Δ hf F hs hd z hz).area H = ENNReal.ofReal (1/4) := by
  let e := Real.arsinh (1/8)
  obtain ⟨he, he'⟩ := quarterCuspDepth_pos_le
  have hSub := finiteCut_cusp_region_inside_of_short_cut Δ F z hz hShort e he he' c
  refine ⟨(isOpen_cuspClassRegionAt _ _ _).measurableSet.preimage continuous_subtype_val.measurable,?_⟩
  rw [finiteCut_area_preimage Δ F z hz hf hs hd _ (hSub.trans (image_mono subset_closure)),
    area_cuspClassRegionAt _ _ he he' c]
  rw [Real.sinh_arsinh]
  norm_num

end WP.Geometry.HyperbolicModel.FiniteCut
