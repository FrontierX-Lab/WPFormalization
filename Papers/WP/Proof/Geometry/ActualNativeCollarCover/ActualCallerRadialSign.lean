import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualBoundaryTraceIdentity

/-! The actual caller occupies ONE real radial half of each incident cut
lift. A genuine point of its original cut component fixes the sign on the
whole closed caller by connectedness and closure. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

variable (Gamma : Subgroup SL(2, ℝ)) [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ)
    (c : Classes.Primitive Gamma) (hc : c ∈ F) (delta : Gamma)

include hc

theorem actual_caller_radial_ne_zero (x : ℍ) (hx : x ∈ cutComponent Gamma F z) :
    (actualCutLiftFermiChart Gamma c delta x).1 ≠ 0 := by
  intro hz
  have hxL := (actualCutLiftFermiChart_zero_iff Gamma c delta x).mp hz
  apply cutComponent_subset Gamma F z hx
  change OrbitSurface.projection Gamma x ∈ cutTrace Gamma F
  refine ⟨c, hc, ?_⟩
  rw [← projection_axisLift Gamma c delta]
  exact mem_image_of_mem _ hxL

theorem actual_closed_caller_radial_nonneg (w : ℍ) (hw : w ∈ cutComponent Gamma F z)
    (hpos : 0 < (actualCutLiftFermiChart Gamma c delta w).1)
    (x : ℍ) (hx : x ∈ pieceDomain Gamma F z) :
    0 ≤ (actualCutLiftFermiChart Gamma c delta x).1 := by
  let f : ℍ → ℝ := fun y => (actualCutLiftFermiChart Gamma c delta y).1
  have hf : Continuous f := continuous_fst.comp (actualCutLiftFermiChart Gamma c delta).continuous
  have hs : cutComponent Gamma F z ⊆ {y | 0 ≤ f y} := by
    intro y hy
    have h := same_strict_sign isPreconnected_connectedComponentIn f hf.continuousOn
      (actual_caller_radial_ne_zero Gamma F z c hc delta) w y hw hy
    rcases h with ⟨_hw, hy⟩ | ⟨hw', _hy⟩
    · exact hy.le
    · exact (hpos.not_gt hw').elim
  exact closure_minimal hs (isClosed_le continuous_const hf) hx

theorem actual_closed_caller_radial_nonpos (w : ℍ) (hw : w ∈ cutComponent Gamma F z)
    (hneg : (actualCutLiftFermiChart Gamma c delta w).1 < 0)
    (x : ℍ) (hx : x ∈ pieceDomain Gamma F z) :
    (actualCutLiftFermiChart Gamma c delta x).1 ≤ 0 := by
  let f : ℍ → ℝ := fun y => (actualCutLiftFermiChart Gamma c delta y).1
  have hf : Continuous f := continuous_fst.comp (actualCutLiftFermiChart Gamma c delta).continuous
  have hs : cutComponent Gamma F z ⊆ {y | f y ≤ 0} := by
    intro y hy
    have h := same_strict_sign isPreconnected_connectedComponentIn f hf.continuousOn
      (actual_caller_radial_ne_zero Gamma F z c hc delta) w y hw hy
    rcases h with ⟨hw', _hy⟩ | ⟨_hw, hy⟩
    · exact (hneg.not_gt hw').elim
    · exact hy.le
  exact closure_minimal hs (isClosed_le hf continuous_const) hx

end WP.V5.Stage1.FermiCollar
