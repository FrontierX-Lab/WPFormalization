import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalConsecutive

/-! No return can have a direct exit at both ends in positive dimension. -/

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

include hc hv hb hx in
theorem no_shared (hN : nonpants G o ho i x)
    {j k r : awake hG o ho i} (hj₀ : ¬ incoming hG i j.val) (hk₀ : ¬ incoming hG i k.val)
    {y z : ℝ} (hy : period o ho j.val G y) (hz : period o ho k.val G z)
    (h : follows hG o ho i j r) (h' : follows hG o ho i r k) : False := by
  obtain ⟨P, hp, hP, r₁, _, hr, _, _⟩ := triplet hG o ho i hc hv hb hx j hj₀ hy
  obtain ⟨Q, hq, hQ, l, r₂, hl, hr', _⟩ := triplet hG o ho i hc hv hb hx k hk₀ hz
  have hj := (only_shadow hG o ho i hc hv hb j hj₀).trans (link_shadow o ho i hp hP hy.1)
  have hk := (only_shadow hG o ho i hc hv hb k hk₀).trans (link_shadow o ho i hq hQ hz.1)
  have h₁ : r₁ = r :=
    unique_after hG o ho i hc hv hb hx ⟨_, _, _, hj, hr.2.2⟩ h
  have h₂ : r₂ = r := by
    have ht := hr'.2.2
    rw [opposite_tip hl.1] at ht
    exact unique_before hG o ho i hc hv hb hx ⟨_, _, _, ht, hk⟩ h'
  subst r₁ r₂
  obtain ⟨u, _, hu⟩ := shift_fix hG o ho i hx 1
  rw [Int.cast_one, one_mul] at hu
  obtain ⟨v, _, hv', hv''⟩ := frame_period hG o ho i hp hy
  obtain ⟨w, _, hw', hw''⟩ := frame_period hG o ho i hq hz
  obtain ⟨e, he⟩ := cycle_generates hG o ho i hc hv hb hx j k r l hj₀ hk₀ hj hk
    hr hr' hl hu hv' hw'
  exact hN _ _ _ _ hy hz u v w hu hv'' hw'' e he

end WP.Geometry.HyperbolicGaps.Normal
