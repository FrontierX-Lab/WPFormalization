import Papers.WP.Proof.RandomGeometry.V5BCNative.QuotientLocalSmooth.Realification

/-! Actual local metric charts of the ORIGINAL SL quotient. The isometric
radius comes from the existing proved quotient-distance formula; analytic
charts are the existing covering local inverses, restricted without replacing
the metric, carrier or manifold atlas. -/
noncomputable section
open Set Metric Filter Topology
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff
namespace WP.V5.Brownian.BC.QuotientLocalSmooth
open WP.Geometry.HyperbolicModel

lemma exists_metric_chart (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (p : OrbitSurface Γ) :
    ∃ E : OpenPartialHomeomorph (OrbitSurface Γ) ℍ,
      p∈E.source ∧ Isometry (fun x : E.source => E x.val) ∧
      (∀ x∈E.source,ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω E x) ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω E.symm := by
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
  obtain ⟨r,hr,hi⟩ := OrbitSurface.exists_ball_projection_isometry Γ z
  let P := (OrbitSurface.localInverse Γ z).symm.restrOpen (ball z r) isOpen_ball
  let E := P.symm
  have hzP : z∈P.source := by
    refine ⟨?_,mem_ball_self hr⟩
    exact (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.self_mem_localInverseAt_target
  have hp : OrbitSurface.projection Γ z∈E.source := by
    change OrbitSurface.projection Γ z∈P.target
    have hh := P.map_source hzP
    simpa only [P,E,OpenPartialHomeomorph.coe_restrOpen,OrbitSurface.localInverse_symm] using hh
  refine ⟨E,hp,?_,?_,?_⟩
  · have hb (x : E.source) : E x.val∈ball z r := (E.map_source x.property).2
    have he (x : E.source) : OrbitSurface.projection Γ (E x.val)=x.val := by
      have hh := E.left_inv x.property
      simpa only [E,P,OpenPartialHomeomorph.symm_symm,OpenPartialHomeomorph.coe_restrOpen,
        OrbitSurface.localInverse_symm] using hh
    apply Isometry.of_dist_eq
    intro x y
    have hh := hi.dist_eq ⟨E x.val,hb x⟩ ⟨E y.val,hb y⟩
    simpa only [he,Subtype.dist_eq] using hh.symm
  · intro x hx
    have hx' : x∈(OrbitSurface.localInverse Γ z).source := hx.1
    exact real_contMDiffAt_of_complex (OrbitSurface.analyticAt_localInverse Γ z hx')
  · have hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω (OrbitSurface.projection Γ) :=
      fun x => real_contMDiffAt_of_complex (OrbitSurface.analytic_projection Γ x)
    simpa only [E,P,OpenPartialHomeomorph.symm_symm,OpenPartialHomeomorph.coe_restrOpen,
      OrbitSurface.localInverse_symm] using hh

end WP.V5.Brownian.BC.QuotientLocalSmooth
