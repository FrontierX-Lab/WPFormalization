import Papers.WP.Proof.Topology.ActualFiniteCutGlobalCuspPartition

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory

open PrimitiveAxisBridge ConvexDomain OriginalBD IntrinsicBoundary RegionCompletion Axial
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicGaussBonnet

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

omit [DiscreteTopology Δ] in
/-- The old signed transport argument, now between two independently constructed components. -/
theorem same_side_transport_between (z w : ℍ) (hz : z ∈ cutOpen Δ F)
    (c : Classes.Primitive Δ) (hc : c ∈ F) (γ δ : Δ)
    (hside : cutLiftSide Δ z c γ = cutLiftSide Δ w c δ) (u : ℍ)
    (hu : u ∈ cutComponent Δ F z) :
    centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c δ)) (klein w)
      (klein ((δ * γ⁻¹ : Δ) • u)) < 0 := by
  have he (y : ℍ) : (liftFrame Δ c δ)⁻¹ • ((δ * γ⁻¹ : Δ) • y) =
      (liftFrame Δ c γ)⁻¹ • y := by
    have hm : (liftFrame Δ c δ)⁻¹ * ((δ * γ⁻¹ : Δ) : SL(2, ℝ)) =
        (liftFrame Δ c γ)⁻¹ := by
      dsimp only [liftFrame]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    change (liftFrame Δ c δ)⁻¹ • (((δ * γ⁻¹ : Δ) : SL(2, ℝ)) • y) = _
    rw [← mul_smul, hm]
  have hn : boundaryAxisAffine (liftFrame Δ c δ) (klein ((δ * γ⁻¹ : Δ) • u)) < 0 ↔
      boundaryAxisAffine (liftFrame Δ c γ) (klein u) < 0 := by
    rw [boundaryAffine_neg_iff, boundaryAffine_neg_iff, he]
  have hp : 0 < boundaryAxisAffine (liftFrame Δ c δ) (klein ((δ * γ⁻¹ : Δ) • u)) ↔
      0 < boundaryAxisAffine (liftFrame Δ c γ) (klein u) := by
    rw [boundaryAffine_pos_iff, boundaryAffine_pos_iff, he]
  have hi : boundaryAxisAffine (liftFrame Δ c γ) (klein z) < 0 ↔
      boundaryAxisAffine (liftFrame Δ c δ) (klein w) < 0 := decide_eq_decide.mp hside
  have hh := component_oriented_strict Δ F z hz c hc γ u hu
  by_cases hγ : boundaryAxisAffine (liftFrame Δ c γ) (klein z) < 0
  · have hδ := hi.mp hγ
    simp only [centerOrientedAffine, hγ, hδ, ite_true] at hh ⊢
    exact hn.mpr hh
  · have hδ := not_iff_not.mpr hi |>.mp hγ
    simp only [centerOrientedAffine, hγ, hδ, ite_false, ContinuousAffineMap.neg_apply,
      neg_lt_zero] at hh ⊢
    exact hp.mpr hh

include hs hd in
/-- Equal physical sides in different lifts force equality of their actual ambient components. -/
theorem same_side_ambient_image (z w : ℍ) (hz : z ∈ cutOpen Δ F) (hw : w ∈ cutOpen Δ F)
    (c : Classes.Primitive Δ) (hc : c ∈ F) (γ δ : Δ)
    (hγL : axisLift Δ c γ ⊆ frontier (pieceDomain Δ F z))
    (hδL : axisLift Δ c δ ⊆ frontier (pieceDomain Δ F w))
    (hside : cutLiftSide Δ z c γ = cutLiftSide Δ w c δ) :
    ambientComponentImage Δ F z = ambientComponentImage Δ F w := by
  let η := δ * γ⁻¹
  let P := liftFrame Δ c δ
  let x := conjugateAxis (liftFrame Δ c γ) 0
  let f := centerOrientedAffine (boundaryAxisAffine P) (klein w)
  have hxL : x ∈ axisLift Δ c γ := (axisLift_eq_normalized Δ c γ).symm ▸ mem_range_self 0
  have hηx : (η : SL(2, ℝ)) • x = conjugateAxis P 0 := by
    dsimp only [η, x, P, liftFrame, conjugateAxis]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul]
  have hηxL : (η : SL(2, ℝ)) • x ∈ axisLift Δ c δ := by
    rw [hηx, axisLift_eq_normalized]
    exact mem_range_self 0
  obtain ⟨d, κ, r, hdF, hr, hηxQ, hgw, hg⟩ :=
    pieceDomain_full_halfplane_germ Δ F hs hd w hw _ (hδL hηxL)
  let Q := liftFrame Δ d κ
  let g := centerOrientedAffine (boundaryAxisAffine Q) (klein w)
  have heL : axisLift Δ c δ = axisLift Δ d κ := by
    by_contra hn
    exact Set.disjoint_left.mp
      (liftLines_pairwise_disjoint Δ F hs hd ⟨c, hc, δ, rfl⟩ ⟨d, hdF, κ, rfl⟩ hn)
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
  have hwside := component_oriented_strict Δ F w hw c hc δ w (mem_cutComponent Δ F w hw)
  have hsign (y : ℍ) (hy : f (klein y) < 0) : g (klein y) < 0 := by
    have hh := same_strict_sign (affine_open_side_preconnected f) (fun u => g (klein u))
      (g.continuous.comp continuous_klein).continuousOn hn w y hwside hy
    rcases hh with ⟨hpos, _⟩ | ⟨_, hneg⟩
    · exact (hgw.not_gt hpos).elim
    · exact hneg
  have hxcl : x ∈ closure (cutComponent Δ F z) :=
    (pieceDomain_closed Δ F z).frontier_subset (hγL hxL)
  have hηcl : (η : SL(2, ℝ)) • x ∈
      closure ((fun y : ℍ => (η : SL(2, ℝ)) • y) '' cutComponent Δ F z) :=
    mem_closure_image (isometry_smul ℍ (η : SL(2, ℝ))).continuous.continuousAt hxcl
  let N := klein ⁻¹' ball (klein ((η : SL(2, ℝ)) • x)) r
  obtain ⟨v, hvN, u, hu, rfl⟩ := mem_closure_iff.mp hηcl N
    (isOpen_ball.preimage continuous_klein) (mem_ball_self hr)
  have hηside := same_side_transport_between Δ F z w hz c hc γ δ hside u hu
  obtain ⟨a, ha, hea⟩ := (hg _ hvN).1.mpr (hsign _ hηside)
  have hηu : (η : SL(2, ℝ)) • u ∈ cutComponent Δ F w := by
    have hea' : a = (η : SL(2, ℝ)) • u := klein_injective hea
    rw [← hea']
    exact ha
  apply ambient_images_eq_of_meet Δ F z w hz
  exact ⟨OrbitSurface.projection Δ u, ⟨u, hu, rfl⟩,
    ⟨η • u, hηu, OrbitSurface.projection_smul Δ η u⟩⟩

include hs hd in
def globalSideMap (p : Σ v : Components Δ F,
    ConnectedComponents (boundary (groupAt Δ F v) (pieceDomain Δ F (lift Δ F v)))) : F × Bool :=
  finiteCutSideEmbedding Δ F hs hd (lift Δ F p.1) (lift_mem Δ F p.1) p.2

theorem globalSideMap_forward (v : Components Δ F)
    (k : ConnectedComponents (boundary (groupAt Δ F v) (pieceDomain Δ F (lift Δ F v)))) :
    globalSideMap Δ F hs hd ⟨v, k⟩ =
      finiteCutSideEmbedding Δ F hs hd (lift Δ F v) (lift_mem Δ F v) k := rfl

/-- Cross-component uniqueness is proved; surjectivity of all two-sided incidences is separate. -/
theorem globalSideMap_injective : Function.Injective (globalSideMap Δ F hs hd) := by
  rintro ⟨v, k⟩ ⟨w, l⟩ he
  let i := boundaryComponentLift Δ F hs hd (lift Δ F v) (lift_mem Δ F v) k
  let j := boundaryComponentLift Δ F hs hd (lift Δ F w) (lift_mem Δ F w) l
  change (i.val.1, cutLiftSide Δ (lift Δ F v) i.val.1.val i.val.2) =
    (j.val.1, cutLiftSide Δ (lift Δ F w) j.val.1.val j.val.2) at he
  have hec : i.val.1 = j.val.1 := congrArg (fun s : F × Bool => s.1) he
  have hes : cutLiftSide Δ (lift Δ F v) i.val.1.val i.val.2 =
      cutLiftSide Δ (lift Δ F w) i.val.1.val j.val.2 := by
    simpa only [hec] using congrArg (fun s : F × Bool => s.2) he
  have hjL : axisLift Δ i.val.1.val j.val.2 ⊆ frontier (pieceDomain Δ F (lift Δ F w)) :=
    hec.symm ▸ j.property
  have hΩ := same_side_ambient_image Δ F hs hd (lift Δ F v) (lift Δ F w)
    (lift_mem Δ F v) (lift_mem Δ F w) i.val.1.val i.val.1.property i.val.2 j.val.2
    i.property hjL hes
  have hpv : OrbitSurface.projection Δ (lift Δ F v) ∈ componentImage Δ F v :=
    ⟨_, mem_cutComponent Δ F _ (lift_mem Δ F v), rfl⟩
  change componentImage Δ F v = componentImage Δ F w at hΩ
  have hpw : OrbitSurface.projection Δ (lift Δ F v) ∈ componentImage Δ F w := hΩ ▸ hpv
  have hvw : v = w := (lift_component Δ F v).symm.trans
    ((componentImage_iff Δ F w _).mp hpw)
  subst w
  have hkl := (finiteCutSideEmbedding Δ F hs hd (lift Δ F v) (lift_mem Δ F v)).injective he
  change k = l at hkl
  subst l
  rfl

/-- The already specified original cusp marking is preserved pointwise in the label fiber. -/
def markedCuspFiber {n : ℕ} (β : Fin n ≃ ParabolicCuspClass Δ) (v : Components Δ F) :
    ParabolicCuspClass (groupAt Δ F v) ≃ {j : Fin n // cuspVertex Δ F (β j) = v} :=
  (cuspFiberEquiv Δ F v).trans
    { toFun c := ⟨β.symm c.val, by simpa only [β.apply_symm_apply] using c.property⟩
      invFun j := ⟨β j.val, j.property⟩
      left_inv c := Subtype.ext (β.apply_symm_apply c.val)
      right_inv j := Subtype.ext (β.symm_apply_apply j.val) }

theorem markedCuspFiber_forward {n : ℕ} (β : Fin n ≃ ParabolicCuspClass Δ)
    (v : Components Δ F) (c : ParabolicCuspClass (groupAt Δ F v)) :
    β (markedCuspFiber Δ F β v c).val =
      finiteCutCuspClassMap Δ F (lift Δ F v) (lift_mem Δ F v) c :=
  β.apply_symm_apply _

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)

def intrinsicCuspIndex (v : Components Δ F) :
    Fin (bordered Δ F hf hs hd v).cusps ≃ ParabolicCuspClass (groupAt Δ F v) := by
  letI := finite_finiteCutCuspClasses Δ F (lift Δ F v) (lift_mem Δ F v) hf
  letI := Fintype.ofFinite (ParabolicCuspClass (groupAt Δ F v))
  exact (Fintype.equivFinOfCardEq (by
    change Fintype.card (ParabolicCuspClass (groupAt Δ F v)) = Nat.card _
    exact Nat.card_eq_fintype_card.symm)).symm

/-- The original Fin(piece.cusps) is now paired with the true original ambient marked labels. -/
def markedIntrinsicCuspEquiv {n : ℕ} (β : Fin n ≃ ParabolicCuspClass Δ) (v : Components Δ F) :
    Fin (bordered Δ F hf hs hd v).cusps ≃ {j : Fin n // cuspVertex Δ F (β j) = v} :=
  (intrinsicCuspIndex Δ F hs hd hf v).trans (markedCuspFiber Δ F β v)

theorem markedIntrinsicCuspEquiv_forward {n : ℕ} (β : Fin n ≃ ParabolicCuspClass Δ)
    (v : Components Δ F) (j : Fin (bordered Δ F hf hs hd v).cusps) :
    β (markedIntrinsicCuspEquiv Δ F hs hd hf β v j).val =
      finiteCutCuspClassMap Δ F (lift Δ F v) (lift_mem Δ F v)
        (intrinsicCuspIndex Δ F hs hd hf v j) := markedCuspFiber_forward Δ F β v _

end WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
