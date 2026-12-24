import Papers.WP.Proof.Geometry.ProjectiveClutchingGauge
import Papers.WP.Proof.Topology.Clutching.ClutchingPlaneGauge
import Papers.WP.Proof.Topology.Clutching.ComplexBoundaryGauge

noncomputable section
namespace WP.Geometry.ComplexClutching
open ProjectiveNodal WP.CircleLift Set Topology Bundle

def projectivePlaneGauge (u₀ u₁ : C(ℂ,ℂ)) (i : Bool) (b : PLine) : ℂ :=
  if i then u₁ (lineChart i b) else u₀ (lineChart i b)

theorem projectivePlaneGauge_continuousOn (u₀ u₁ : C(ℂ,ℂ)) (i : Bool) :
    ContinuousOn (projectivePlaneGauge u₀ u₁ i) (lineChart i).source := by
  cases i
  · exact u₀.continuous.comp_continuousOn (lineChart false).continuousOn
  · exact u₁.continuous.comp_continuousOn (lineChart true).continuousOn

theorem projectivePlaneGauge_ne_zero (u₀ u₁ : C(ℂ,ℂ))
    (h₀ : ∀ z,u₀ z≠0) (h₁ : ∀ z,u₁ z≠0) (i : Bool) (b : PLine) :
    projectivePlaneGauge u₀ u₁ i b≠0 := by
  cases i
  · exact h₀ _
  · exact h₁ _

theorem projectivePlaneGauge_cross (f g : C(Circle,ℂ)) (hf : ∀ z,f z≠0)
    (u₀ u₁ : C(ℂ,ℂ)) (h₁ : ∀ z,u₁ z≠0)
    (hpair : ∀ (z : ℂ) (hz : z≠0),u₀ z/u₁ z⁻¹=g (phase z hz)/f (phase z hz))
    (b : PLine) (hb : b∈projectiveClutchingOverlap) :
    projectivePlaneGauge u₀ u₁ false b * radialClutchingScalar f b =
      projectivePlaneGauge u₀ u₁ true b * radialClutchingScalar g b := by
  have hz := overlap_coordinate_ne_zero b hb
  have hi : lineChart true b=(lineChart false b)⁻¹ := by
    have h := lineChart_transition_formula false true (lineChart false b)
      (by simpa [lineOverlap] using hz)
    change lineChart true (pointPatch false (lineChart false b))=_ at h
    have he : pointPatch false (lineChart false b)=b := (lineChart false).left_inv hb.1
    rw [he] at h
    simpa [lineTransition] using h
  have hh := (div_eq_div_iff (h₁ (lineChart false b)⁻¹) (hf (phase _ hz))).mp
    (hpair (lineChart false b) hz)
  simp only [projectivePlaneGauge,Bool.false_eq_true,ite_false,ite_true,
    radialClutchingScalar,dite_eq_left hz,hi]
  linear_combination (‖lineChart false b‖ : ℂ)*hh

/-- Equal covering winding produces nonzero continuous gauges on the two original projective
charts, with the exact scalar identity required by their actual core transitions. -/
theorem exists_projective_clutching_gauges (f g : C(Circle,ℂ))
    (hf : ∀ z,f z≠0) (hg : ∀ z,g z≠0)
    (hw : winding (normalizedLoop (phaseMap f hf))=winding (normalizedLoop (phaseMap g hg))) :
    ∃ a : Bool → PLine → ℂ,
      (∀ i b,b∈(lineChart i).source → a i b≠0) ∧
      (∀ i,ContinuousOn (a i) (lineChart i).source) ∧
      (∀ b,b∈projectiveClutchingOverlap →
        a false b * radialClutchingScalar f b = a true b * radialClutchingScalar g b) := by
  have hz : winding (normalizedLoop (phaseMap (boundaryRatio g f hf)
      (boundaryRatio_ne_zero g f hg hf)))=0 := by
    rw [winding_boundaryRatio g f hg hf,hw,sub_self]
  obtain ⟨u₀,u₁,h₀,h₁,hpair,_⟩ := exists_plane_gauge_pair (boundaryRatio g f hf)
    (boundaryRatio_ne_zero g f hg hf) hz
  refine ⟨projectivePlaneGauge u₀ u₁,?_,projectivePlaneGauge_continuousOn u₀ u₁,?_⟩
  · intro i b _
    exact projectivePlaneGauge_ne_zero u₀ u₁ h₀ h₁ i b
  · exact projectivePlaneGauge_cross f g hf u₀ u₁ h₁ hpair

/-- The equality of the original covering windings constructs a genuine base-preserving
complex-linear homeomorphism between the actual clutching total spaces on P¹(ℂ). -/
theorem exists_clutching_bundle_homeomorph_of_winding_eq (f g : C(Circle,ℂ))
    (hf : ∀ z,f z≠0) (hg : ∀ z,g z≠0)
    (hw : winding (normalizedLoop (phaseMap f hf))=winding (normalizedLoop (phaseMap g hg))) :
    ∃ e : ClutchingTotal f hf ≃ₜ ClutchingTotal g hg,
      ∃ Φ : ∀ b,ClutchingFiber f hf b ≃L[ℂ] ClutchingFiber g hg b,
        ∀ b v,e ⟨b,v⟩=⟨b,Φ b v⟩ := by
  obtain ⟨a,hne,hcont,hcross⟩ := exists_projective_clutching_gauges f g hf hg hw
  exact ⟨clutchingGaugeHomeomorph f g hf hg a hne hcont hcross,
    clutchingGaugeFiberEquiv f g hf hg a hne,
    clutchingGaugeHomeomorph_fiber f g hf hg a hne hcont hcross⟩

end WP.Geometry.ComplexClutching
