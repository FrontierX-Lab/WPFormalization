import Papers.WP.Proof.Topology.ActualMarkedCutGraphConnected

/-! The original ordered cut catalog labels the side of a genuine lifted wall
at any point in its chamber. Two distinct chambers along one lifted wall
have different signed labels, even if they project to the same component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge Axial ConvexDomain GlobalFactory RegionCompletion
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

variable (Δ : Subgroup SL(2,ℝ)) [IsCancelSMul Δ ℍ]

/-- Transport a lift and its basepoint by the same original deck element. -/
theorem cutLiftSide_translate (z : ℍ) (c : Classes.Primitive Δ) (γ δ : Δ) :
    cutLiftSide Δ (δ • z) c (δ * γ) = cutLiftSide Δ z c γ := by
  apply decide_eq_decide.mpr
  rw [boundaryAffine_neg_iff,boundaryAffine_neg_iff]
  change (((liftFrame Δ c (δ * γ))⁻¹) • ((δ : SL(2,ℝ)) • z)).re < 0 ↔
    (((liftFrame Δ c γ)⁻¹) • z).re < 0
  have hFrame : liftFrame Δ c (δ * γ) = (δ : SL(2,ℝ)) * liftFrame Δ c γ := by
    simp only [liftFrame,Subgroup.coe_mul,mul_assoc]
  rw [hFrame,mul_inv_rev,mul_smul,inv_smul_smul]

omit [IsCancelSMul Δ ℍ] in
/-- Translate the complete lifted line, using the same ordered cut class. -/
theorem axisLift_translate (c : Classes.Primitive Δ) (γ δ : Δ) :
    (fun z : ℍ => δ • z) '' axisLift Δ c γ = axisLift Δ c (δ * γ) := by
  ext y
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨t,rfl⟩ := (mem_axisLift Δ c γ u).mp hu
    exact (mem_axisLift Δ c (δ * γ) _).mpr ⟨t,mul_smul δ γ _⟩
  · intro hy
    obtain ⟨t,rfl⟩ := (mem_axisLift Δ c (δ * γ) y).mp hy
    exact ⟨γ • (Classes.representative Δ c).axis t,
      (mem_axisLift Δ c γ _).mpr ⟨t,rfl⟩,(mul_smul δ γ _).symm⟩

/-- The sign of the original lifted wall is constant throughout one
actual open cut chamber. -/
theorem cutLiftSide_eq_in_chamber (F : Finset (Classes.Primitive Δ))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (c : Classes.Primitive Δ)
    (hc : c ∈ F) (γ : Δ) (w : ℍ) (hw : w ∈ cutComponent Δ F z) :
    cutLiftSide Δ z c γ = cutLiftSide Δ w c γ := by
  apply decide_eq_decide.mpr
  have h := component_oriented_strict Δ F z hz c hc γ w hw
  by_cases hzNeg : boundaryAxisAffine (liftFrame Δ c γ) (klein z) < 0
  · exact iff_of_true hzNeg (by simpa only [centerOrientedAffine,hzNeg,ite_true] using h)
  · have hwPos : 0 < boundaryAxisAffine (liftFrame Δ c γ) (klein w) := by
      simpa only [centerOrientedAffine,hzNeg,ite_false,ContinuousAffineMap.neg_apply,neg_lt_zero]
        using h
    exact iff_of_false hzNeg hwPos.not_gt

variable [DiscreteTopology Δ]

/-- A point and a whole wall in its closed chamber determine precisely the
original ordered side catalog entry, with its actual downstairs vertex. -/
theorem original_sideVertex_of_lift {k : ℕ}
    (κ : Fin k → Classes.Primitive Δ) (hi : Function.Injective κ)
    (hs : ∀ e, Set.InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
      (Ico 0 (Classes.length Δ (κ e))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
    (e : Fin k) (γ : Δ) (z : ℍ) (hz : z ∈ cutOpen Δ (orderedCut Δ κ))
    (hL : axisLift Δ (κ e) γ ⊆ frontier (pieceDomain Δ (orderedCut Δ κ) z)) :
    sideVertex Δ κ hi hs hd (e,finTwoEquiv.symm (cutLiftSide Δ z (κ e) γ)) =
      factoryVertex Δ (orderedCut Δ κ) z hz := by
  let F := orderedCut Δ κ
  let v := factoryVertex Δ F z hz
  let w := GlobalFactory.lift Δ F v
  let δ := factoryTransporter Δ F z hz
  let c := orderedCutEquiv Δ κ hi e
  have he : c.val = κ e := rfl
  have hU := factoryTransporter_spec Δ F z hz
  have hC := translated_domain Δ F F z w δ hU
  have hFr := (Homeomorph.smul δ).image_frontier (pieceDomain Δ F z)
  change (fun p : ℍ => δ • p) '' frontier (pieceDomain Δ F z) =
    frontier ((fun p : ℍ => δ • p) '' pieceDomain Δ F z) at hFr
  rw [hC] at hFr
  have hWL : axisLift Δ c.val (δ * γ) ⊆ frontier (pieceDomain Δ F w) := by
    rw [← axisLift_translate,← hFr,he]
    exact image_mono hL
  have hδz := hU.subset ⟨z,mem_cutComponent Δ F z hz,rfl⟩
  have hB : cutLiftSide Δ w c.val (δ * γ) = cutLiftSide Δ z (κ e) γ := by
    refine (cutLiftSide_eq_in_chamber Δ F w (lift_mem Δ F v) c.val c.property (δ * γ)
      (δ • z) hδz).trans ?_
    rw [he,cutLiftSide_translate]
  let i : BoundaryCutLift Δ F w := ⟨(c,δ * γ),hWL⟩
  have hm := original_lift_half_label Δ κ hi hs hd v i
  change markedSideEquiv Δ κ hi hs hd
    ⟨v,boundaryCutLiftComponent Δ F w i⟩ =
      ((orderedCutEquiv Δ κ hi).symm c,finTwoEquiv.symm (cutLiftSide Δ w c.val (δ*γ))) at hm
  rw [hB,(orderedCutEquiv Δ κ hi).symm_apply_apply] at hm
  change ((markedSideEquiv Δ κ hi hs hd).symm
    (e,finTwoEquiv.symm (cutLiftSide Δ z (κ e) γ))).1 = v
  rw [← hm,(markedSideEquiv Δ κ hi hs hd).symm_apply_apply]

/-- For a single actual line, equal oriented signs on its frontier force
equality of the upstairs chambers themselves. -/
theorem cutComponent_eq_of_common_signed_lift
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z w : ℍ) (hz : z ∈ cutOpen Δ F) (hw : w ∈ cutOpen Δ F)
    (c : Classes.Primitive Δ) (hc : c ∈ F) (γ : Δ)
    (hzL : axisLift Δ c γ ⊆ frontier (pieceDomain Δ F z))
    (hwL : axisLift Δ c γ ⊆ frontier (pieceDomain Δ F w))
    (hSame : cutLiftSide Δ z c γ = cutLiftSide Δ w c γ) :
    cutComponent Δ F z = cutComponent Δ F w := by
  let P := liftFrame Δ c γ
  let x := conjugateAxis P 0
  let f := centerOrientedAffine (boundaryAxisAffine P) (klein w)
  have hxL : x ∈ axisLift Δ c γ := (axisLift_eq_normalized Δ c γ).symm ▸ mem_range_self 0
  obtain ⟨d,δ,r,hdF,hr,hxQ,hgw,hg⟩ :=
    pieceDomain_full_halfplane_germ Δ F hs hd w hw x (hwL hxL)
  let Q := liftFrame Δ d δ
  let g := centerOrientedAffine (boundaryAxisAffine Q) (klein w)
  have hLine : axisLift Δ c γ = axisLift Δ d δ := by
    by_contra hn
    exact Set.disjoint_left.mp
      (liftLines_pairwise_disjoint Δ F hs hd ⟨c,hc,γ,rfl⟩ ⟨d,hdF,δ,rfl⟩ hn)
      hxL ((axisLift_eq_normalized Δ d δ).symm ▸ hxQ)
  have hn (y : ℍ) (hy : f (klein y) < 0) : g (klein y) ≠ 0 := by
    intro he
    have hyQ := (boundaryAxisAffine_zero_iff Q y).mp
      ((centerOrientedAffine_zero _ _ _).mp he)
    have hyP : y ∈ range (conjugateAxis P) := by
      rw [← axisLift_eq_normalized,hLine,axisLift_eq_normalized]
      exact hyQ
    exact hy.ne ((centerOrientedAffine_zero _ _ _).mpr
      ((boundaryAxisAffine_zero_iff P y).mpr hyP))
  have hwf := component_oriented_strict Δ F w hw c hc γ w (mem_cutComponent Δ F w hw)
  have hSign (y : ℍ) (hy : f (klein y) < 0) : g (klein y) < 0 := by
    rcases same_strict_sign (affine_open_side_preconnected f) (fun u => g (klein u))
      (g.continuous.comp continuous_klein).continuousOn hn w y hwf hy with h | h
    · exact (hgw.not_gt h.1).elim
    · exact h.2
  have hxcl : x ∈ closure (cutComponent Δ F z) :=
    (pieceDomain_closed Δ F z).frontier_subset (hzL hxL)
  let N := klein ⁻¹' ball (klein x) r
  obtain ⟨y,hyB,hyz⟩ := mem_closure_iff.mp hxcl N
    (isOpen_ball.preimage continuous_klein) (mem_ball_self hr)
  have hyf : f (klein y) < 0 := by
    have h := same_side_transport_between Δ F z w hz c hc γ γ hSame y hyz
    simpa only [mul_inv_cancel,one_smul] using h
  obtain ⟨u,huw,he⟩ := (hg _ hyB).1.mpr (hSign y hyf)
  have hyw : y ∈ cutComponent Δ F w := klein_injective he ▸ huw
  exact (cutComponent_eq_of_mem Δ F z y hyz).trans (cutComponent_eq_of_mem Δ F w y hyw).symm

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
