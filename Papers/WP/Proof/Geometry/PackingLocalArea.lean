import Papers.WP.Proof.External.HyperbolicSurfacePacking
import Papers.WP.Proof.Geometry.LocalAreaGluing
import Papers.WP.Proof.Geometry.PoincareBallArea

noncomputable section
open scoped UpperHalfPlane
open MeasureTheory Set Metric
namespace WP.External.HyperbolicPacking
namespace QuotientSurface
variable (S:QuotientSurface) (hcomplete:S.domain=univ)
include hcomplete

lemma mem_domain_complete (z:ℍ) : z∈S.domain := by rw [hcomplete];trivial

theorem project_dist_le (z w:ℍ) : dist (S.project z) (S.project w)≤dist z w := by
  rw [S.quotient_distance z (S.mem_domain_complete hcomplete z) w
    (S.mem_domain_complete hcomplete w)]
  have hb : BddBelow (range (fun δ:S.Γ => dist z (δ.val w))) := by
    refine ⟨0,?_⟩
    rintro _ ⟨δ,rfl⟩
    exact dist_nonneg
  have h := csInf_le hb (mem_range_self (f:=fun δ:S.Γ => dist z (δ.val w)) 1)
  simpa using h

theorem continuous_project : Continuous S.project := by
  have h : LipschitzWith 1 S.project := LipschitzWith.of_dist_le_mul fun z w => by
    simpa only [ENNReal.coe_one, NNReal.coe_one, one_mul] using S.project_dist_le hcomplete z w
  exact h.continuous

theorem project_image_ball (z:ℍ) (r:ℝ) :
    S.project '' Metric.ball z r=Metric.ball (S.project z) r := by
  ext p
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (S.project_dist_le hcomplete w z).trans_lt hw
  · intro hp
    obtain ⟨w,hw,hwp⟩ := S.surjective_on_domain p
    have hdist : sInf (range (fun δ:S.Γ => dist z (δ.val w)))<r := by
      rw [←S.quotient_distance z (S.mem_domain_complete hcomplete z) w hw,hwp,dist_comm]
      exact hp
    obtain ⟨a,⟨δ,rfl⟩,hδ⟩ := exists_lt_of_csInf_lt (range_nonempty _) hdist
    refine ⟨δ.val w,?_,?_⟩
    · simpa only [mem_ball,dist_comm] using hδ
    · apply Eq.trans _ hwp
      apply (S.fibers (δ.val w) (S.mem_domain_complete hcomplete _) w hw).mpr
      refine ⟨δ⁻¹,?_⟩
      simp

theorem area_image_of_injOn {A:Set ℍ} (hA:MeasurableSet A)
    (hinj:Set.InjOn S.project A) : S.area (S.project '' A)=volume A := by
  apply WP.Geometry.HyperbolicArea.measure_image_of_locally_measure_image
    volume S.area S.project (S.continuous_project hcomplete) ?_ hA hinj
  intro z
  obtain ⟨r,hr,_,_,harea⟩ := S.local_area z (by simp [hcomplete])
  exact ⟨Metric.ball z r,isOpen_ball,mem_ball_self hr,harea⟩

theorem project_injOn_ball_of_thick {p:S.Point} (hp:Thick S p)
    (z:ℍ) (hz:S.project z=p) (r:ℝ) (hr:r≤epsilon) :
    Set.InjOn S.project (Metric.ball z r) := by
  intro x hx y hy hxy
  obtain ⟨δ,hδ⟩ := (S.fibers x (S.mem_domain_complete hcomplete x)
    y (S.mem_domain_complete hcomplete y)).mp hxy
  by_cases he:δ=1
  · simpa [he] using hδ
  · have hbound := dist_triangle z (δ.val x) (δ.val z)
    rw [δ.val.dist_eq,hδ,dist_comm z y] at hbound
    have hx' : dist x z<r := hx
    have hy' : dist y z<r := hy
    have := hp z hz δ he
    linarith

/-- Original embedded_disk_area, proved from the original complete-domain,
Thick, quotient-distance and local-area data. No packing field is used. -/
theorem embedded_disk_area (p:S.Point) (hp:Thick S p) (r:ℝ)
    (hr:0≤r) (hrε:r≤epsilon) :
    S.area (Metric.ball p r)=ENNReal.ofReal (diskArea r) := by
  obtain ⟨z,_,hz⟩ := S.surjective_on_domain p
  rw [←hz,←S.project_image_ball hcomplete z r]
  rw [S.area_image_of_injOn hcomplete measurableSet_ball
    (S.project_injOn_ball_of_thick hcomplete hp z hz r hrε)]
  exact WP.Geometry.HyperbolicArea.volume_ball z r hr

end QuotientSurface

/-- Every core collar is an open set by its original infDist definition. -/
theorem coreCollar_isOpen {S:QuotientSurface} (C:PrimitiveGeometry S) (γ:C.Primitive) :
    IsOpen (coreCollar C γ) :=
  isOpen_lt (continuous_infDist_pt _) continuous_const

/-- The original collar-measurability field follows without restricting to
thin cores; no collar theorem or classification is assumed. -/
theorem collars_measurable {S:QuotientSurface} (C:PrimitiveGeometry S) :
    ∀γ∈thinCores C,MeasurableSet (coreCollar C γ) := by
  intro γ _
  exact (coreCollar_isOpen C γ).measurableSet

end WP.External.HyperbolicPacking
