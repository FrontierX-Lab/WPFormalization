import Papers.WP.Proof.Geometry.HyperbolicSubgroupLoops
import Papers.WP.Proof.Geometry.HyperbolicMeasure
import Papers.WP.Proof.External.ShortComplementaryRegionGeometry
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ProperEndHyperbolic
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ProperEndParabolic
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ProperEndTrivial
import Papers.WP.Proof.Geometry.ParabolicPowerFrame

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.Geometry.Classical
open Set WP.Geometry.HyperbolicModel
open WP.V5.Stage1.CyclicMetric WP.V5.Stage1.CyclicFaces
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry

/-- ONE approved ordinary composition: finite-area proper annular ends
of actual complete finitely generated free discrete quotients are primitive
parabolic ends. BJP (2005), printed485–487/504. Exact scope approval:
_out/v5-stage1/reviews/finite-area-proper-end-bjp/approval.json,
candidate SHA4f42059f890deab005730fbcfcbdcf2f669d20c45b996be390af0f3fc3127a00.
No native partial-core application, graph, carrier or area bound is asserted. -/
theorem finite_area_proper_end_parabolic :
  ∀ (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ],
    Γ.FG →
    ∀ (f : ClosedLoop (OrbitSurface Γ)) (E : CuspEndBoundedBy f),
    OrbitSurface.area Γ (range E.map) ≠ ⊤ →
    ∀ (x : ℍ), OrbitSurface.projection Γ x ∈ range E.map →
    ∃ δ : Γ,
      δ ≠ 1 ∧ |Matrix.trace (δ : SL(2,ℝ)).val| = 2 ∧
      (∀ (η : Γ) (m : ℕ), 2 ≤ m → η^m ≠ δ) ∧
      MulAction.stabilizer Γ
        (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' range E.map) x) = Subgroup.zpowers δ := by
  intro Γ _ _ _hFG f E hFin x hx
  let U := range E.map
  let H := componentGroup Γ U x
  let V := connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x
  let S := OrbitSurface.projection H '' V
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ (componentGroup_le Γ U x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ (componentGroup_le Γ U x)
  have hGeo := proper_cylinder_component_geometry Γ f E x hx
  obtain ⟨hClosed, hNoncompact, hFront, hArea⟩ := hGeo
  have hFinH : OrbitSurface.area H S ≠ ⊤ := fun he => hFin (hArea.symm.trans he)
  obtain ⟨γ,hGen⟩ := connected_stabilizer_eq_zpowers_of_boundary_cylinder Γ U
    E.closedEmbedding.isEmbedding.toHomeomorph x hx
  have hH : H = Subgroup.zpowers (γ : SL(2,ℝ)) := by
    change (MulAction.stabilizer Γ V).map Γ.subtype = _
    rw [hGen,MonoidHom.map_zpowers]
    rfl
  have hγ : γ ≠ 1 := by
    intro he
    have hBot : H = ⊥ := by
      rw [hH,he,Subgroup.coe_one,Subgroup.zpowers_one_eq_bot]
    exact hFinH (trivial_cyclic_noncompact_region_area_top H hBot hClosed hFront hNoncompact)
  have hTr : |Matrix.trace (γ : SL(2,ℝ)).val| = 2 := by
    refine le_antisymm (le_of_not_gt ?_) (FreeLoops.abs_trace_ge_two Γ γ)
    intro hg
    exact hFinH (hyperbolic_cyclic_noncompact_region_area_top
      (γ : SL(2,ℝ)) hg H hH hClosed hFront hNoncompact)
  obtain ⟨P,δ,q,m,hq,hm,hForm,hShift,hTrace,hPrim,hRoot,_⟩ :=
    exists_actual_parabolic_cusp_frame Γ γ hγ hTr
  have hmQ : (m:ℝ)*q ≠ 0 := mul_ne_zero (by exact_mod_cast hm.ne') hq
  have hPower : inFrame P (γ : SL(2,ℝ)) = unipotent ((m:ℝ)*q) ∨
      inFrame P (γ : SL(2,ℝ)) = -unipotent ((m:ℝ)*q) := by
    have h := signed_inFrame_zpow_in_cusp_frame P (δ : SL(2,ℝ)) q hq hForm (m:ℤ)
    have hSL : (γ : SL(2,ℝ)) = (δ : SL(2,ℝ))^m := by
      rw [hRoot]
      rfl
    simpa only [Int.cast_natCast,zpow_natCast,←hSL] using h
  obtain ⟨R,hTail⟩ := parabolic_cyclic_high_tail_of_finite_area H P
    (γ : SL(2,ℝ)) ((m:ℝ)*q) hmQ hPower hH hClosed hFront hNoncompact hFinH
  have hMem {z : ℍ} (hZ : OrbitSurface.projection H z ∈ S) : z ∈ V := by
    rw [←ConvexDomain.preimage_imageDomain H V (componentGroup_invariant Γ U x)]
    exact hZ
  let w : ℍ := ⟨⟨0, Real.exp (R+1)⟩,Real.exp_pos _⟩
  have hw : R < Real.log w.im := by
    change R < Real.log (Real.exp (R+1))
    rw [Real.log_exp]
    linarith
  have hw' : R < Real.log (q +ᵥ w).im := by simpa only [UpperHalfPlane.vadd_im] using hw
  have hδS : δ ∈ MulAction.stabilizer Γ V := by
    apply mem_component_stabilizer_of_point Γ U x δ (P • w)
      (hMem (hTail w hw))
    change (δ : SL(2,ℝ)) • (P • w) ∈ V
    rw [hShift w]
    exact hMem (hTail (q +ᵥ w) hw')
  have hδγ : δ ∈ Subgroup.zpowers γ := hGen ▸ hδS
  have hγδ : γ ∈ Subgroup.zpowers δ := by
    rw [hRoot]
    exact (Subgroup.zpowers δ).pow_mem (Subgroup.mem_zpowers δ) _
  refine ⟨δ,fun he => ?_,hTrace,hPrim,?_⟩
  · apply hγ
    simpa only [he,one_pow] using hRoot
  · change MulAction.stabilizer Γ V = Subgroup.zpowers δ
    rw [hGen]
    apply le_antisymm
    · rintro u hu
      obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
      exact (Subgroup.zpowers δ).zpow_mem hγδ n
    · rintro u hu
      obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
      exact (Subgroup.zpowers γ).zpow_mem hδγ n

end WP.Geometry.Classical
