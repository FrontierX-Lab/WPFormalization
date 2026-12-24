import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFourCuspOldShoreLabels

/-! Each open side of the local Jordan cut, with its four actual ends
removed, lies in one literal native fine chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Function Metric Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.External.PantsCluster WP.Topology.SurfaceMarkedPointMotion
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.GlobalFactory

/-- A connected open marked planar region of the actual local chamber
belongs to one original fine cut vertex whenever it avoids all fine cuts. -/
theorem original_marked_planar_region_in_one_fine_vertex
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) {W : Set (OrbitSurface Δ)}
    (B : W ≃ₜ fourPuncturePlane) (Ω : Set ℂ) (hOpen : IsOpen Ω) (hPre : IsPreconnected Ω)
    (hAvoid : ∀ p : W, (B p).val ∈ Ω → p.val ∈ complement Δ F)
    (p₀ : W) (hP₀ : (B p₀).val ∈ Ω) :
    ∃ c : Components Δ F, ∀ p : W, (B p).val ∈ Ω → p.val ∈ componentImage Δ F c := by
  let f : W → ℂ := Subtype.val ∘ B
  let S := f ⁻¹' Ω
  have hEmb := fourPuncturePlane_isOpen.isOpenEmbedding_subtypeVal.comp B.isOpenEmbedding
  have hS : IsPreconnected S := by
    apply hEmb.isInducing.isPreconnected_image.mp
    have hRan : range f = fourPuncturePlane := by
      change range (Subtype.val ∘ B) = _
      rw [B.surjective.range_comp]
      exact Subtype.range_coe
    rw [image_preimage_eq_inter_range,hRan,←finite_marked_complement]
    exact preconnected_open_diff_finite Ω hOpen hPre _ (finite_range _)
  let U := Subtype.val '' S
  have hU : IsPreconnected U := hS.image _ continuous_subtype_val.continuousOn
  have hSub : U ⊆ complement Δ F := by
    rintro p ⟨q,hq,rfl⟩
    exact hAvoid q hq
  let j : complement Δ F → OrbitSurface Δ := Subtype.val
  have hQ : IsPreconnected (j ⁻¹' U) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe,inter_eq_right.mpr hSub]
    exact hU
  let p₀' : complement Δ F := ⟨p₀.val,hAvoid p₀ hP₀⟩
  have hp₀ : p₀' ∈ j ⁻¹' U := ⟨p₀,hP₀,rfl⟩
  refine ⟨ConnectedComponents.mk p₀',fun p hp => ?_⟩
  let p' : complement Δ F := ⟨p.val,hAvoid p hp⟩
  have hP : p' ∈ j ⁻¹' U := ⟨p,hp,rfl⟩
  exact (componentImage_iff Δ F _ p').mpr
    (ConnectedComponents.coe_eq_coe'.mpr (hQ.subset_connectedComponent hp₀ hP))

private theorem preconnected_complex_outside_closed_unit :
    IsPreconnected ((closedBall (0 : ℂ) 1)ᶜ) := by
  have hSet : (closedBall (0 : ℂ) 1)ᶜ = Inv.inv '' (ball (0 : ℂ) 1 \ {0}) := by
    ext z
    simp only [mem_compl_iff,mem_closedBall_zero_iff,not_le]
    constructor
    · intro hz
      have hp : 0 < ‖z‖ := zero_lt_one.trans hz
      have hn : z ≠ 0 := norm_pos_iff.mp hp
      refine ⟨z⁻¹,⟨mem_ball_zero_iff.mpr ?_,inv_ne_zero hn⟩,inv_inv z⟩
      rw [norm_inv]
      exact (inv_lt_one₀ hp).mpr hz
    · rintro ⟨w,hw,rfl⟩
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hw.2)).mpr (mem_ball_zero_iff.mp hw.1)
  rw [hSet]
  exact (WP.Topology.PlanarMarkedPointMotion.isPreconnected_ball_diff_singleton
    (0 : ℂ) 1 zero_lt_one).image _ (continuousOn_inv₀.mono (sdiff_subset_compl _ _))

/-- The exact marked interior and exterior of a native replacement
curve each select a single actual new fine vertex. -/
theorem original_marked_jordan_side_in_one_fine_vertex
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) {W : Set (OrbitSurface Δ)}
    (B : W ≃ₜ fourPuncturePlane) (E : ℂ ≃ₜ ℂ) (inside : Bool)
    (hAvoid : ∀ p : W, ‖E.symm (B p).val‖ ≠ 1 → p.val ∈ complement Δ F)
    (p₀ : W) (hP₀ : if inside then ‖E.symm (B p₀).val‖ < 1 else 1 < ‖E.symm (B p₀).val‖) :
    ∃ c : Components Δ F, ∀ p : W,
      (if inside then ‖E.symm (B p).val‖ < 1 else 1 < ‖E.symm (B p).val‖) →
        p.val ∈ componentImage Δ F c := by
  let U := if inside then ball (0 : ℂ) 1 else (closedBall (0 : ℂ) 1)ᶜ
  have hU : IsOpen U := by
    cases inside <;> simp only [U,Bool.false_eq_true,ite_false,ite_true]
    · exact isClosed_closedBall.isOpen_compl
    · exact isOpen_ball
  have hPre : IsPreconnected U := by
    cases inside <;> simp only [U,Bool.false_eq_true,ite_false,ite_true]
    · exact preconnected_complex_outside_closed_unit
    · exact isPreconnected_ball
  have hRead (p : W) : (B p).val ∈ E '' U ↔
      if inside then ‖E.symm (B p).val‖ < 1 else 1 < ‖E.symm (B p).val‖ := by
    rw [←E.preimage_symm,mem_preimage]
    cases inside <;> simp only [U,Bool.false_eq_true,ite_false,ite_true,mem_ball_zero_iff,
      mem_compl_iff,mem_closedBall_zero_iff,not_le]
  have hSub (p : W) (h : (B p).val ∈ E '' U) : p.val ∈ complement Δ F := by
    apply hAvoid p
    have he := (hRead p).mp h
    cases inside
    · exact he.ne'
    · exact he.ne
  obtain ⟨c,hc⟩ := original_marked_planar_region_in_one_fine_vertex Δ F B (E '' U)
    (E.isOpenMap _ hU) (hPre.image _ E.continuous.continuousOn) hSub p₀ ((hRead p₀).mpr hP₀)
  exact ⟨c,fun p hp => hc p ((hRead p).mpr hp)⟩

#print axioms original_marked_jordan_side_in_one_fine_vertex

end WP.V5.BoundaryRelabelProposal
