import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualRibbonKleinWidth

/-! A projected edge rail retains its exact vertex point when the
written right endpoint is expressed using the original deck change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Metric
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable {N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)} {R : NetworkRotation N}
variable {x : OrbitSurface Γ} {a : DartAt N x → ℝ}

theorem ActualVertexRailChart.exists_original_lift_of_target
    (C : ActualVertexRailChart N R x a) (z : ℂ) (hz : z ∈ C.chart.target) :
    ∃ w : ℍ, klein w = z ∧ OrbitSurface.projection Γ w = C.chart.symm z := by
  rw [C.chart_target] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  have he := C.chart_eq w hw
  refine ⟨w,rfl,?_⟩
  rw [←he,C.chart.left_inv]
  rw [C.chart_source]
  exact mem_image_of_mem _ hw

theorem projectedKleinRail_eq_vertexChart {F : C(ℝ × ℝ,ℂ)}
    {s : I ≃ₜ I} {r : C(I,ℝ)} (hF : ∀ p : I × I, ‖F ((s p.1).val,r p.2)‖ < 1)
    (C : ActualVertexRailChart N R x a) (p : I × I) (z : ℂ) (hz : z ∈ C.chart.target)
    (he : F ((s p.1).val,r p.2) = z) :
    projectedKleinRail (Γ := Γ) F s r hF p = C.chart.symm z := by
  obtain ⟨w,hW,hπ⟩ := C.exists_original_lift_of_target z hz
  rw [projectedKleinRail_eq_projection F s r hF p w (he.trans hW.symm),hπ]

theorem projectedKleinRail_eq_deck_vertexChart {F : C(ℝ × ℝ,ℂ)}
    {s : I ≃ₜ I} {r : C(I,ℝ)} (hF : ∀ p : I × I, ‖F ((s p.1).val,r p.2)‖ < 1)
    (C : ActualVertexRailChart N R x a) (γ : Γ) (p : I × I) (z : ℂ)
    (hz : z ∈ C.chart.target)
    (he : F ((s p.1).val,r p.2) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) z) :
    projectedKleinRail (Γ := Γ) F s r hF p = C.chart.symm z := by
  obtain ⟨w,hW,hπ⟩ := C.exists_original_lift_of_target z hz
  rw [←hW,kleinAction_klein] at he
  change F ((s p.1).val,r p.2) = klein (γ • w) at he
  rw [projectedKleinRail_eq_projection F s r hF p (γ • w) he,OrbitSurface.projection_smul,hπ]

/-- Near the marked zero endpoint the entire local rail lies inside its
original covering sheet. This is an ambient neighborhood in both real parameters. -/
theorem ActualVertexRailChart.railPoint_eventually_mem_target
    (C : ActualVertexRailChart N R x a) (i : Fin C.n) (b : Bool) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 ((0 : ℝ),(0 : ℝ)), C.railPoint i b q.1 q.2 ∈ C.chart.target := by
  have hC : Continuous (fun q : ℝ × ℝ => C.railPoint i b q.1 q.2) :=
    continuous_const.add (C.model.continuous i b)
  have hEq : C.railPoint i b 0 0 = klein C.center := by
    rw [ActualVertexRailChart.railPoint,C.model.floor _ _ _ le_rfl,zero_smul,add_zero]
  have hp : C.railPoint i b 0 0 ∈ C.chart.target := by
    rw [hEq,←C.center_mem_chart.2]
    exact C.chart.map_source C.center_mem_chart.1
  exact hC.continuousAt.eventually (C.chart.open_target.mem_nhds hp)

end WP.V5.Stage1.GeodesicNeighborhood
