import Papers.WP.Proof.Geometry.ActualFiniteCutBoundaryCatalog

/-! At most one native component abuts a given original lift on either
of its two signed sides. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Metric _root_.Topology
open scoped UpperHalfPlane MatrixGroups Pointwise Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain Axial
open WP.Geometry.HyperbolicGaussBonnet

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- The actual sign beside an original wall uniquely specifies an
incident open component, keeping the original fine cut unchanged. -/
theorem native_components_eq_of_shared_wall_same_side
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z w : ℍ) (hz : z ∈ cutOpen Δ F) (hw : w ∈ cutOpen Δ F)
    (c : Classes.Primitive Δ) (hc : c ∈ F) (b : Δ)
    (hLz : axisLift Δ c b ⊆ frontier (pieceDomain Δ F z))
    (hLw : axisLift Δ c b ⊆ frontier (pieceDomain Δ F w))
    (hSide : cutLiftSide Δ z c b = cutLiftSide Δ w c b) :
    cutComponent Δ F z = cutComponent Δ F w := by
  let P := liftFrame Δ c b
  let x := conjugateAxis P 0
  have hx : x ∈ axisLift Δ c b := (axisLift_eq_normalized Δ c b).symm ▸ mem_range_self 0
  obtain ⟨d,k,r,hdF,hr,hxQ,hgz,hg⟩ :=
    pieceDomain_full_halfplane_germ Δ F hs hd z hz x (hLz hx)
  let Q := liftFrame Δ d k
  let f := centerOrientedAffine (boundaryAxisAffine P) (klein z)
  let g := centerOrientedAffine (boundaryAxisAffine Q) (klein z)
  have hL : axisLift Δ c b = axisLift Δ d k := by
    by_contra hn
    exact Set.disjoint_left.mp
      (liftLines_pairwise_disjoint Δ F hs hd ⟨c,hc,b,rfl⟩ ⟨d,hdF,k,rfl⟩ hn)
      hx ((axisLift_eq_normalized Δ d k).symm ▸ hxQ)
  have hn (y : ℍ) (hy : f (klein y) < 0) : g (klein y) ≠ 0 := by
    intro he
    have hyQ := (boundaryAxisAffine_zero_iff Q y).mp ((centerOrientedAffine_zero _ _ _).mp he)
    have hyP : y ∈ range (conjugateAxis P) := by
      rw [← axisLift_eq_normalized,hL,axisLift_eq_normalized]
      exact hyQ
    exact hy.ne ((centerOrientedAffine_zero _ _ _).mpr ((boundaryAxisAffine_zero_iff P y).mpr hyP))
  have hzSide := component_oriented_strict Δ F z hz c hc b z (mem_cutComponent Δ F z hz)
  have hSame (y : ℍ) (hy : f (klein y) < 0) : g (klein y) < 0 := by
    have H := same_strict_sign (affine_open_side_preconnected f) (fun v => g (klein v))
      (g.continuous.comp continuous_klein).continuousOn hn z y hzSide hy
    rcases H with ⟨hpos,_⟩ | ⟨_,hneg⟩
    · exact (hgz.not_gt hpos).elim
    · exact hneg
  have hCenters : centerOrientedAffine (boundaryAxisAffine P) (klein w) = f := by
    have he : boundaryAxisAffine P (klein z) < 0 ↔ boundaryAxisAffine P (klein w) < 0 :=
      decide_eq_decide.mp hSide
    unfold f centerOrientedAffine
    by_cases hz' : boundaryAxisAffine P (klein z) < 0
    · simp only [hz',he.mp hz',ite_true]
    · simp only [hz',show ¬ boundaryAxisAffine P (klein w) < 0 from fun hw' => hz' (he.mpr hw'),ite_false]
  have hxC : x ∈ closure (cutComponent Δ F w) :=
    (pieceDomain_closed Δ F w).frontier_subset (hLw hx)
  let N := klein ⁻¹' ball (klein x) r
  obtain ⟨y,hyN,hyW⟩ := (_root_.mem_closure_iff.mp hxC) N
    (isOpen_ball.preimage continuous_klein) (mem_ball_self hr)
  have hySide := component_oriented_strict Δ F w hw c hc b y hyW
  change centerOrientedAffine (boundaryAxisAffine P) (klein w) (klein y) < 0 at hySide
  rw [hCenters] at hySide
  obtain ⟨v,hv,hvy⟩ := (hg _ hyN).1.mpr (hSame _ hySide)
  have hVY : v = y := klein_injective hvy
  have hyZ : y ∈ cutComponent Δ F z := hVY ▸ hv
  exact (cutComponent_eq_of_mem Δ F z y hyZ).trans (cutComponent_eq_of_mem Δ F w y hyW).symm

#print axioms native_components_eq_of_shared_wall_same_side

end WP.V5.BoundaryRelabelProposal
