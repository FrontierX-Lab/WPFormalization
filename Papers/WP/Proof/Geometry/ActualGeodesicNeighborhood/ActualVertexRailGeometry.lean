import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualVertexRailChart

/-! The actual vertex chart carries the original rails to the literal
section of the embedded geodesic graph and fills an ambient neighborhood
at each positive cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Metric
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood.ActualVertexRailChart

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable {N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)} {R : NetworkRotation N}
variable {p : OrbitSurface Γ} {angle : DartAt N p → ℝ}
variable (C : ActualVertexRailChart N R p angle)

/-- The raw rail expressed in the single actual Klein sheet. -/
def railPoint (i : Fin C.n) (b : Bool) (s r : ℝ) : ℂ :=
  klein C.center + C.model.rail i b (s,r)

/-- The written origin is the exact actual Klein coordinate of the
original vertex in its covering sheet. -/
theorem center_mem_chart : p ∈ C.chart.source ∧ C.chart p = klein C.center := by
  have hC : C.center ∈ ball C.center C.radius := mem_ball_self C.radius_pos
  have h := C.chart_eq C.center hC
  rw [C.center_projection] at h
  exact ⟨C.chart_source.symm ▸ ⟨C.center,hC,C.center_projection⟩,h⟩

/-- The original geodesic floor lifts to the actual rail's exact
longitudinal parameter, with no restriction on its chosen oriented dart. -/
theorem railPoint_floor (i : Fin C.n) (b : Bool) (t : Icc (0 : ℝ) C.length) :
    C.railPoint i b ((C.parameter i t).val * ‖klein (C.lift i C.length) - klein C.center‖) 0 =
      klein (C.lift i t.val) := by
  have h : 0 ≤ (C.parameter i t).val * ‖klein (C.lift i C.length) - klein C.center‖ :=
    mul_nonneg (C.parameter i t).property.1 (norm_nonneg _)
  rw [railPoint,C.model.floor i b _ h]
  exact (C.ray i t).symm

theorem railPoint_seam (i : Fin C.n) (r : ℝ) :
    C.railPoint i true 0 r = C.railPoint (finRotate C.n i) false 0 r := by
  rw [railPoint,railPoint,C.model.seam]

/-- Any positive original collar point in the vertex sheet avoids the
actual support. The comparison uses the full exact graph germ. -/
theorem railPoint_away (i : Fin C.n) (b : Bool) (s r : ℝ)
    (hs : 0 ≤ s) (hr : 0 < r) (hChart : C.railPoint i b s r ∈ C.chart.target) :
    C.chart.symm (C.railPoint i b s r) ∉ N.support := by
  intro hSupport
  have he := C.chart.right_inv hChart
  have h : C.railPoint i b s r ∈ C.chart '' (N.support ∩ C.chart.source) :=
    ⟨C.chart.symm (C.railPoint i b s r),⟨hSupport,C.chart.map_target hChart⟩,he⟩
  rw [C.chart_graph] at h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h.1
  obtain ⟨a,b',ha,hb',hab,hj⟩ := hj
  have hLen : 0 ≤ C.length := C.radius_pos.le.trans C.radius_le
  let t : Icc (0 : ℝ) C.length := ⟨C.length,hLen,le_rfl⟩
  let q := (C.parameter j t).val * ‖klein (C.lift j C.length) - klein C.center‖
  have hQ : 0 ≤ q := mul_nonneg (C.parameter j t).property.1 (norm_nonneg _)
  have hEnd : klein (C.lift j C.length) =
      klein C.center + q • unitRay (angle (C.dart j)) := C.ray j t
  rw [hEnd,smul_add,←add_assoc,←add_smul,hab,one_smul,smul_smul] at hj
  have hh : C.model.rail i b (s,r) = (b' * q) • unitRay ((angle ∘ C.dart) j) := by
    exact add_left_cancel hj.symm
  exact C.model.away i j b s r (b' * q) hs hr (mul_nonneg hb' hQ) hh

/-- A prescribed positive longitudinal and radial cutoff still covers
a genuine ambient open neighborhood of the original vertex. -/
theorem exists_railPoint_cover (S H : ℝ) (hS : 0 < S) (hH : 0 < H) :
    ∃ V : Set (OrbitSurface Γ), IsOpen V ∧ p ∈ V ∧
      ∀ q ∈ V, ∃ (i : Fin C.n) (b : Bool) (s r : ℝ),
        0 ≤ s ∧ s < S ∧ 0 ≤ r ∧ r < H ∧
        C.railPoint i b s r ∈ C.chart.target ∧ C.chart.symm (C.railPoint i b s r) = q := by
  obtain ⟨ε,hε,hCover⟩ := C.model.cover S H hS hH
  let Ω := C.chart.target ∩ ball (klein C.center) ε
  have hΩ : IsOpen Ω := C.chart.open_target.inter isOpen_ball
  have hΩSub : Ω ⊆ C.chart.symm.source := fun _ h => h.1
  let V := C.chart.symm '' Ω
  have hV : IsOpen V := C.chart.symm.isOpen_image_of_subset_source hΩ hΩSub
  obtain ⟨hp,hpChart⟩ := C.center_mem_chart
  have hpV : p ∈ V := ⟨C.chart p,
    ⟨C.chart.map_source hp,hpChart.symm ▸ mem_ball_self hε⟩,C.chart.left_inv hp⟩
  refine ⟨V,hV,hpV,?_⟩
  rintro q ⟨z,⟨hzChart,hzBall⟩,rfl⟩
  have hz : z - klein C.center ∈ ball (0 : ℂ) ε := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (dist_eq_norm z (klein C.center)).symm ▸ hzBall
  obtain ⟨i,b,s,r,hs,hsS,hr,hrH,he⟩ := hCover _ hz
  have he' : C.railPoint i b s r = z := by
    rw [railPoint,←he]
    abel
  exact ⟨i,b,s,r,hs,hsS,hr,hrH,he'.symm ▸ hzChart,congrArg C.chart.symm he'⟩

end WP.V5.Stage1.GeodesicNeighborhood.ActualVertexRailChart
