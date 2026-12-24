import Papers.WP.Proof.Geometry.ActualCarrierCore.Definitions

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierHull
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.BasedCarrier

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- Every point of the ACTUAL lifted primitive carrier lies on a genuine
periodic axis of the SAME actual image subgroup. No RN/SP/hull field. -/
theorem liftedPathCarrier_subset_core : liftedPathCarrier B s z ⊆
    CoreCover.coreDomain (carrierPSLGroup B hc l s z hz) := by
  intro x hx
  change JoinedIn (B.surface.project ⁻¹' carrier B s) z x at hx
  have hp : B.surface.project x ∈ carrier B s := hx.target_mem
  obtain ⟨γ, hγ, hpγ⟩ := mem_iUnion₂.mp hp
  obtain ⟨w, ⟨t, rfl⟩, hproj⟩ := hpγ
  obtain ⟨d, hd⟩ := (CoherentLift.source_lift_projection_eq_iff B.surface hc l
    ((B.curves.representative γ).axis t) x).mp hproj
  let a : ℝ → ℍ := fun r => d • (B.curves.representative γ).axis r
  change a t = x at hd
  have ha : Isometry a := (isometry_smul ℍ (d : SL(2, ℝ))).comp
    (B.curves.representative γ).isometry
  have hK : ∀ r, B.surface.project (a r) ∈ carrier B s := by
    intro r
    change B.surface.project (d • (B.curves.representative γ).axis r) ∈ carrier B s
    rw [CarrierMonodromy.source_project_smul B.surface hc l]
    exact mem_iUnion₂.mpr ⟨γ, hγ, ⟨(B.curves.representative γ).axis r, ⟨r, rfl⟩, rfl⟩⟩
  have hzt : JoinedIn (B.surface.project ⁻¹' carrier B s) z (a t) := by
    rw [hd]
    exact hx
  have ht0 : JoinedIn (B.surface.project ⁻¹' carrier B s) (a t) (a 0) := by
    refine ⟨{
      toFun := fun u => a ((1 - (u : ℝ)) * t)
      continuous_toFun := ha.continuous.comp (by fun_prop)
      source' := by simp
      target' := by simp }, fun u => hK ((1 - (u : ℝ)) * t)⟩
  have hbase := hzt.trans ht0
  let g := d * CarrierAxes.axisElement B.surface B.curves l γ * d⁻¹
  have htrans : ∀ r, g • a r = a (r + B.curves.length γ) := by
    intro r
    dsimp only [g, a]
    rw [mul_smul, mul_smul, inv_smul_smul, CarrierAxes.axisElement_translates]
  have hperiod : g • a 0 = a (B.curves.length γ) := by simpa only [zero_add] using htrans 0
  have hg := CarrierAxes.period_mem_carrierDeckGroup B.surface hc l (carrier B s) z hz
    a ha.continuous hK hbase g (B.curves.length γ) hperiod
  have hgPSL : pslHom B.surface l g ∈ carrierPSLGroup B hc l s z hz := ⟨g, hg, rfl⟩
  have hPSLtrans : ∀ r, pslHom B.surface l g • a r = a (r + B.curves.length γ) :=
    fun r => (pslHom_action B.surface l g (a r)).trans (htrans r)
  have hAx : IsAxial (pslHom B.surface l g) :=
    ⟨a, ha, B.curves.length γ, (B.curves.representative γ).period_pos, hPSLtrans⟩
  apply CoreCover.axisSet_subset_core (carrierPSLGroup B hc l s z hz) (pslHom B.surface l g) hgPSL hAx
  rw [axisSet_eq_range _ a ha (B.curves.length γ) (B.curves.representative γ).period_pos hPSLtrans]
  exact ⟨t, hd⟩

end WP.V5.Stage1.CarrierHull
