import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalBalancedPhase

/-! Read the specified balanced chord as an embedded returning arc. -/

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
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection G
local notation "P" => wallFrame U o ho i
local notation "R" => ray o ho i

include hc hv hb hx in
theorem central_arc {j : BoundaryWall U} {s T : ℝ} (h : active (event hG o ho i) j)
    (hT : 0 ≤ T) (hj : R s T ∈ j.val)
    (hf : ∀ k : G, move hG k i = j → ∀ u v, k • R s u ≠ R s v) :
    InjOn (π ∘ R s) (Icc 0 T) := by
  obtain ⟨hn,he⟩ := (active_iff_uncrossed hG o ho i hc hv hb hx j).mp h
  have hs := (wall_region o ho i j hc hv hb hn s).mp ⟨T,hT,hj⟩
  have hne (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hT' : v ≤ T) :
      π (R s u) ≠ π (R s v) := by
    intro eq
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff G _ _).mp eq
    by_cases hi : i = move hG g i
    · exact stabilizer_no_return hG o ho i hx g hi.symm _ _ _ huv hg
    by_cases hi' : i = move hG g j
    · have h' : move hG g⁻¹ i = j := by rw [hi',move_inv]
      exact hf _ h' v u (by rw [← hg,inv_smul_smul])
    by_cases hj' : move hG g i = j
    · exact hf _ hj' _ _ hg
    by_cases hj'' : move hG g j = j
    · have h' := slope_stabilizer hG o ho j g hj'' (R s u)
      rw [hg] at h'
      exact (slope_strict o ho i hc hv j hs huv).ne h'
    have hp := (same_side o ho i hc hv hb hi hi' hj' hj''
      (z := g • R s 0) (w := g • R s T)
      ⟨_,ray_begin o ho i s,rfl⟩ ⟨_,hj,rfl⟩ hs).mp (he g hi hi' hj' hj'')
    exact segment_nocross o ho i s T g hp u v hu (huv.le.trans hT') hg
  intro u hu v hv' eq
  exact le_antisymm (le_of_not_gt fun e => hne _ _ hv'.1 e hu.2 eq.symm)
    (le_of_not_gt fun e => hne _ _ hu.1 e hv'.2 eq)

end WP.Geometry.HyperbolicGaps.Normal
