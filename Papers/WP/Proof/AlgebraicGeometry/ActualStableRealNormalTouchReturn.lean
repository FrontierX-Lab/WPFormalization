import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalReturnExposes
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalTouch

/-! A return with a peripheral first word always belongs to an exterior pair of pants. -/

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

omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
theorem return_matrix {g : G} {A P : SL(2, ℝ)} (hA : neighbors A x)
    (ha : same (matrix o ho i g) A) {j : BoundaryWall U} (hp : same (link o ho i j) P)
    (hP : aligned P) {t : ℝ} (ht : same (matrix o ho j g) (diagonal t)) :
    A = peripheral P (-t) ∧ 0 < -t := by
  have h₀ : same P P := Or.inl rfl
  have he : same A (peripheral P (-t)) := by
    rw [peripheral,neg_neg]
    exact (ha.symm.trans (frame_link o ho i hp g)).trans ((h₀.mul ht).mul h₀.inv)
  have h : A = peripheral P (-t) := by
    rcases he with e|e
    · exact e
    have hh : tau A = -tau (peripheral P (-t)) := by
      rw [e,tau,tau,Matrix.SpecialLinearGroup.coe_neg,Matrix.neg_apply,Matrix.neg_apply,neg_add]
    rw [peripheral_trace] at hh
    linarith [hA.left, Real.cosh_pos (-t / 2)]
  have h₁ := hA.signs.2.2.1
  rw [h,peripheral_column] at h₁
  have h₂ := mul_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0) hP.2.2.1) hP.2.2.2
  have h₃ := Real.sinh_pos_iff.mp (pos_of_mul_pos_right h₁ h₂.le)
  exact ⟨h,by linarith⟩

include hG hc hv hb hx in
theorem touch_of_return {g : G} {A : SL(2, ℝ)} (hA : neighbors A x)
    (ha : same (matrix o ho i g) A) (he : active (event hG o ho i) (move hG g i))
    {j : BoundaryWall U} (hj : i ≠ j) (hg : Runs o ho j g) :
    Touch hG o ho i (move hG g i) := by
  obtain ⟨t,ht,hm⟩ : ∃ t, period o ho j G |t| ∧ same (matrix o ho j g) (diagonal t) := by
    obtain ⟨y,hy,h|h⟩ := hg
    · exact ⟨y, by rwa [abs_of_pos hy.1],h⟩
    exact ⟨-y, by rwa [abs_neg,abs_of_pos hy.1],h⟩
  obtain ⟨P,hp,hP⟩ := link_exists hG o ho i hc hv hb hx ht hj
  obtain ⟨hm',ht'⟩ := return_matrix o ho i hA ha hp hP hm
  rw [abs_of_neg (neg_pos.mp ht')] at ht
  let r : awake hG o ho i := ⟨_,he⟩
  have hr := translated_region hG o ho i hc hv hb hx g (awake.ne _ _ _ _ r) ha 0
  simp only [Int.cast_zero,zero_mul,slide_zero] at hr
  have hr' := hr hA
  rw [hm'] at hr'
  obtain ⟨h₁,h₂⟩ := return_exposes hG o ho i hc hv hb hx hj ht hp hP r hr'
  exact ⟨⟨j,h₁⟩,h₂,g,hg,rfl⟩

end WP.Geometry.HyperbolicGaps.Normal
