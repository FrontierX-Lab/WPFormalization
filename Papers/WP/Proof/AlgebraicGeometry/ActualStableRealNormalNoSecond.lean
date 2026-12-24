import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalTouchReturn
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalSeparate

/-! An exterior return cannot have two exterior ends outside the pants case. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods

variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x)


open OrderTrace

include hc hv hb hx in
theorem no_second (hN : nonpants G o ho i x)
    {j r : awake hG o ho i} (hj : ¬ incoming hG i j.val) {y : ℝ}
    (hy : period o ho j.val G y) (hf : follows hG o ho i j r)
    {M : SL(2, ℝ)} (hM : neighbors M x)
    (heq : gap hG o ho i r = Ioo (leftTip M) (rightTip M x))
    {g : G} (ha : same (matrix o ho i g) (origin M x))
    (he : active (event hG o ho i) (move hG g i))
    {k : BoundaryWall U} (hk : i ≠ k) (hg : Runs o ho k g) : False := by
  have hA := origin_neighbors hM
  obtain ⟨t,ht,hm⟩ : ∃ t, period o ho k G |t| ∧ same (matrix o ho k g) (diagonal t) := by
    obtain ⟨z,hz,h|h⟩ := hg
    · exact ⟨z, by rwa [abs_of_pos hz.1],h⟩
    exact ⟨-z, by rwa [abs_neg,abs_of_pos hz.1],h⟩
  obtain ⟨P,hp,hP⟩ := link_exists hG o ho i hc hv hb hx ht hk
  obtain ⟨hm',ht'⟩ := return_matrix o ho i hA ha hp hP hm
  rw [abs_of_neg (neg_pos.mp ht')] at ht
  let s : awake hG o ho i := ⟨_,he⟩
  have hr := translated_region hG o ho i hc hv hb hx g (awake.ne _ _ _ _ s) ha 0
  simp only [Int.cast_zero,zero_mul,slide_zero] at hr
  have hr' := hr hA
  rw [hm'] at hr'
  obtain ⟨h₁,h₂⟩ := return_exposes hG o ho i hc hv hb hx hk ht hp hP s hr'
  let w : awake hG o ho i := ⟨k,h₁⟩
  have hd := (only_shadow hG o ho i hc hv hb w h₂).trans (link_shadow o ho i hp hP ht.1)
  have hright := opposite_tip hA
  rw [opposite_origin, hm'] at hright
  rw [hright] at heq
  exact no_shared hG o ho i hc hv hb hx hN (k := w) hj h₂ hy ht hf ⟨_,_,_,heq,hd⟩

end WP.Geometry.HyperbolicGaps.Normal
