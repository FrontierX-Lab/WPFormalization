import Papers.WP.Proof.Topology.ActualFiniteCutGlobalLabels
import Papers.WP.Proof.Topology.ActualFiniteCutSideCatalogEquivalence

/-! Original labelled physical sides read the same one-sided local
neighborhood across an arbitrary change of the other native cuts. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open Set Filter Function Metric Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory

open PrimitiveAxisBridge ConvexDomain OriginalBD IntrinsicBoundary RegionCompletion Axial MarkedCut
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicGaussBonnet

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- A retained physical half-side is a limit of the same original
one-sided chamber points in the two actual fine cut quotients. -/
theorem original_same_signed_side_eventually_in_new_chamber
    (F F' : Finset (Classes.Primitive Δ))
    (hs : ∀ d ∈ F', InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ d).axis) (Ico 0 (Classes.length Δ d)))
    (hd : ∀ d ∈ F', ∀ c ∈ F', d ≠ c → Disjoint (Classes.trace Δ d) (Classes.trace Δ c))
    (z w : ℍ) (hz : z ∈ cutOpen Δ F) (hw : w ∈ cutOpen Δ F')
    (c : Classes.Primitive Δ) (hc : c ∈ F) (hc' : c ∈ F') (γ δ : Δ)
    (hδL : axisLift Δ c δ ⊆ frontier (pieceDomain Δ F' w))
    (hside : cutLiftSide Δ z c γ = cutLiftSide Δ w c δ)
    (x : ℍ) (hxL : x ∈ axisLift Δ c γ) :
    ∀ᶠ u in 𝓝[cutComponent Δ F z] x,
      OrbitSurface.projection Δ u ∈ ambientComponentImage Δ F' w := by
  let η := δ * γ⁻¹
  let P := liftFrame Δ c δ
  let f := centerOrientedAffine (boundaryAxisAffine P) (klein w)
  have hηxL : (η : SL(2, ℝ)) • x ∈ axisLift Δ c δ := by
    rw [axisLift_eq_normalized] at hxL ⊢
    obtain ⟨t,rfl⟩ := hxL
    refine ⟨t,?_⟩
    dsimp only [η,P,liftFrame,conjugateAxis]
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul]
  obtain ⟨d, κ, r, hdF, hr, hηxQ, hgw, hg⟩ :=
    pieceDomain_full_halfplane_germ Δ F' hs hd w hw _ (hδL hηxL)
  let Q := liftFrame Δ d κ
  let g := centerOrientedAffine (boundaryAxisAffine Q) (klein w)
  have heL : axisLift Δ c δ = axisLift Δ d κ := by
    by_contra hn
    exact Set.disjoint_left.mp
      (liftLines_pairwise_disjoint Δ F' hs hd ⟨c, hc', δ, rfl⟩ ⟨d, hdF, κ, rfl⟩ hn)
      hηxL ((axisLift_eq_normalized Δ d κ).symm ▸ hηxQ)
  have hn (y : ℍ) (hy : f (klein y) < 0) : g (klein y) ≠ 0 := by
    intro he
    have hyQ := (boundaryAxisAffine_zero_iff Q y).mp
      ((centerOrientedAffine_zero _ _ _).mp he)
    have hyP : y ∈ range (conjugateAxis P) := by
      rw [← axisLift_eq_normalized, heL, axisLift_eq_normalized]
      exact hyQ
    have hzero : f (klein y) = 0 := (centerOrientedAffine_zero _ _ _).mpr
      ((boundaryAxisAffine_zero_iff P y).mpr hyP)
    exact (ne_of_lt hy) hzero
  have hwside := component_oriented_strict Δ F' w hw c hc' δ w (mem_cutComponent Δ F' w hw)
  have hsign (y : ℍ) (hy : f (klein y) < 0) : g (klein y) < 0 := by
    have hh := same_strict_sign (affine_open_side_preconnected f) (fun u => g (klein u))
      (g.continuous.comp continuous_klein).continuousOn hn w y hwside hy
    rcases hh with ⟨hpos, _⟩ | ⟨_, hneg⟩
    · exact (hgw.not_gt hpos).elim
    · exact hneg
  let N := ball (klein ((η : SL(2, ℝ)) • x)) r
  have hCont : Continuous (fun u : ℍ => klein ((η : SL(2, ℝ)) • u)) :=
    continuous_klein.comp (isometry_smul ℍ (η : SL(2, ℝ))).continuous
  have hNear : ∀ᶠ u in 𝓝[cutComponent Δ F z] x, klein ((η : SL(2, ℝ)) • u) ∈ N :=
    ((hCont.tendsto x).eventually_mem (isOpen_ball.mem_nhds (mem_ball_self hr))).filter_mono inf_le_left
  filter_upwards [hNear, self_mem_nhdsWithin] with u huN hu
  have hηside := same_side_transport_between Δ F z w hz c hc γ δ hside u hu
  obtain ⟨a, ha, hea⟩ := (hg _ huN).1.mpr (hsign _ hηside)
  have hηu : (η : SL(2, ℝ)) • u ∈ cutComponent Δ F' w := by
    have hea' : a = (η : SL(2, ℝ)) • u := klein_injective hea
    rw [←hea']
    exact ha
  exact ⟨η • u, hηu, OrbitSurface.projection_smul Δ η u⟩

/-- The original global half-side catalogue realizes that exact signed
label by a complete lifted physical line in its own true chamber. -/
theorem original_global_signed_side_realized_at_lift
    (F : Finset (Classes.Primitive Δ))
    (hS : ∀ d ∈ F, InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ d).axis) (Ico 0 (Classes.length Δ d)))
    (hD : ∀ d ∈ F, ∀ j ∈ F, d ≠ j → Disjoint (Classes.trace Δ d) (Classes.trace Δ j))
    (c : Classes.Primitive Δ) (hc : c ∈ F) (b : Bool) :
    let s := (globalSideEquiv Δ F hS hD).symm (⟨c,hc⟩,b)
    let z := lift Δ F s.1
    ∃ γ : Δ, axisLift Δ c γ ⊆ frontier (pieceDomain Δ F z) ∧ cutLiftSide Δ z c γ = b := by
  dsimp only
  let s := (globalSideEquiv Δ F hS hD).symm (⟨c,hc⟩,b)
  let z := lift Δ F s.1
  let t := boundaryComponentLift Δ F hS hD z (lift_mem Δ F s.1) s.2
  have ht : boundaryCutLiftComponent Δ F z t = s.2 :=
    boundaryComponentLift_spec Δ F hS hD z (lift_mem Δ F s.1) s.2
  have h := (catalog_signature Δ F hS hD z (lift_mem Δ F s.1) t).symm
  rw [ht] at h
  have hs : finiteCutSideEmbedding Δ F hS hD z (lift_mem Δ F s.1) s.2 = (⟨c,hc⟩,b) :=
    (globalSideEquiv Δ F hS hD).apply_symm_apply _
  have hSig := h.trans hs
  have hClass : t.val.1.val = c := congrArg (fun a : F × Bool => a.1.val) hSig
  have hSide : cutLiftSide Δ z t.val.1.val t.val.2 = b := congrArg Prod.snd hSig
  have hWall := congrArg (fun d : Classes.Primitive Δ => axisLift Δ d t.val.2) hClass
  have hSign := congrArg (fun d : Classes.Primitive Δ => cutLiftSide Δ z d t.val.2) hClass
  exact ⟨t.val.2,hWall ▸ t.property,hSign.symm.trans hSide⟩

#print axioms original_same_signed_side_eventually_in_new_chamber
#print axioms original_global_signed_side_realized_at_lift

end WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
