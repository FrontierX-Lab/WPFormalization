import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalTranslateChord

/-! An endpoint-only test for actual simple arcs in the projected core. -/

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


theorem side_matrix (s t : ℝ) (g : G) :
    sideValue o ho i s (g • ray o ho i s t) = excess s (matrix o ho i g • fermiPoint t s) := by
  rw [sideValue,ray,matrix,mul_smul,mul_smul]
  rfl

theorem segment_nocross (s T : ℝ) (g : G)
    (h : 0 < sideValue o ho i s (g • ray o ho i s 0) *
      sideValue o ho i s (g • ray o ho i s T)) (u v : ℝ) (hu : 0 ≤ u) (hT : u ≤ T) :
    g • ray o ho i s u ≠ ray o ho i s v := by
  rw [side_matrix,side_matrix] at h
  intro he
  have h₀ := excess_crossing _ _ h hu hT
  rw [← side_matrix, he, side_ray,sub_self] at h₀
  exact h₀ rfl

def chordTest (j : BoundaryWall U) : Prop :=
  i ≠ j ∧ ∃ s T, 0 ≤ T ∧ ray o ho i s T ∈ j.val ∧
    ∀ g : G, g ≠ 1 → 0 < sideValue o ho i s (g • ray o ho i s 0) *
      sideValue o ho i s (g • ray o ho i s T)

theorem simple_chord {j : BoundaryWall U} (hj : chordTest (G := G) o ho i j) :
    simpleNormal (G := G) o ho i j := by
  obtain ⟨hn,s,T,hT,hj,h⟩ := hj
  refine ⟨hn,s,T,hT,hj,?_⟩
  intro g u v hu ht hv
  by_cases he : g = 1
  · rw [he,one_smul]
    exact (ray_isometry o ho i s).injective.ne ht.ne
  exact segment_nocross o ho i s T g (h g he) u v hu (ht.le.trans hv)

variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x)

include hc hv hb hx in
theorem active_iff_chord (j : BoundaryWall U) :
    active (event hG o ho i) j ↔ chordTest (G := G) o ho i j := by
  rw [active_iff_simple hG o ho i hc hv hb hx]
  refine ⟨?_,simple_chord o ho i⟩
  rintro ⟨hn,s,T,hT,hj,h⟩
  exact ⟨hn,s,T,hT,hj,fun _ hg => translated_chord hG o ho i hc hv hb hn hT hj h hg⟩

end WP.Geometry.HyperbolicGaps.Normal
