import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.Mobius

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledWeightCocycle
open WP.Geometry.HyperbolicModel Set Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology Manifold
variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original quotient chart reads the actual covering local inverse. -/
lemma oldChart_value (p q : OrbitSurface Γ) :
    chartAt ℂ p q = (OrbitSurface.localInverse Γ (OrbitSurface.representative Γ p) q : ℂ) := rfl

/-- All original old-chart inverse functions use the literal projection,
not a new marking or a separately selected realization. -/
lemma oldChart_inverse (p : OrbitSurface Γ) (z : ℂ) :
    (chartAt ℂ p).symm z = OrbitSurface.projection Γ (UpperHalfPlane.ofComplex z) := by
  rw [OrbitSurface.chartAt_eq_localInverse,OpenPartialHomeomorph.coe_trans_symm,OrbitSurface.localInverse_symm]
  rfl

lemma oldChart_target_im (p : OrbitSurface Γ) (z : ℂ) (hz : z ∈ (chartAt ℂ p).target) : 0 < z.im := by
  rw [←(chartAt ℂ p).right_inv hz,oldChart_value]
  exact UpperHalfPlane.im_pos _

/-- A single ACTUAL deck transformation gives the complete covering
inverse germ. The original projection equality and covering are used. -/
lemma localInverse_projection_deck_germ (a z : ℍ)
    (hz : OrbitSurface.projection Γ z ∈ (OrbitSurface.localInverse Γ a).source) :
    ∃gamma : Γ,
      (fun w : ℍ => OrbitSurface.localInverse Γ a (OrbitSurface.projection Γ w)) =ᶠ[𝓝 z]
        (fun w : ℍ => gamma • w) := by
  let l := OrbitSurface.localInverse Γ a
  have hp : OrbitSurface.projection Γ (l (OrbitSurface.projection Γ z)) = OrbitSurface.projection Γ z := by
    simpa only [l,OrbitSurface.localInverse_symm] using l.left_inv hz
  obtain ⟨gamma,hgamma⟩ := (OrbitSurface.projection_eq_iff Γ z (l (OrbitSurface.projection Γ z))).mp hp.symm
  have hgammaZ : gamma • z ∈ l.target := by rw [hgamma];exact l.map_source hz
  have hnear : ∀ᶠ w in 𝓝 z, gamma • w ∈ l.target :=
    (continuous_const_smul gamma).continuousAt (l.open_target.mem_nhds hgammaZ)
  refine ⟨gamma,?_⟩
  filter_upwards [hnear] with w hw
  simpa only [l,OrbitSurface.localInverse_symm,OrbitSurface.projection_smul] using l.right_inv hw

/-- The derivative of every original old-to-old transition is the
already formalized actual SL Moebius derivative, on its true domain. -/
lemma oldChart_projection_deck_germ (p : OrbitSurface Γ) (z : ℍ)
    (hz : OrbitSurface.projection Γ z ∈ (chartAt ℂ p).source) :
    ∃gamma : Γ,
      (fun w : ℂ => chartAt ℂ p (OrbitSurface.projection Γ (UpperHalfPlane.ofComplex w))) =ᶠ[𝓝 (z:ℂ)]
        mobiusComplex (gamma:SL(2,ℝ)) := by
  have hsource : OrbitSurface.projection Γ z ∈
      (OrbitSurface.localInverse Γ (OrbitSurface.representative Γ p)).source := by
    change OrbitSurface.projection Γ z ∈
      (OrbitSurface.localInverse Γ (OrbitSurface.representative Γ p)).source ∧ _ at hz
    exact hz.1
  obtain ⟨gamma,hgerm⟩ := localInverse_projection_deck_germ Γ (OrbitSurface.representative Γ p) z hsource
  have hcont : ContinuousAt UpperHalfPlane.ofComplex (z:ℂ) :=
    (UpperHalfPlane.contMDiffAt_ofComplex (n := (1:ℕ)) z.im_pos).continuousAt
  have ht : Tendsto UpperHalfPlane.ofComplex (𝓝 (z:ℂ)) (𝓝 z) := by
    simpa only [UpperHalfPlane.ofComplex_apply] using hcont.tendsto
  have hnear : ∀ᶠ w in 𝓝 (z:ℂ),
      OrbitSurface.localInverse Γ (OrbitSurface.representative Γ p)
        (OrbitSurface.projection Γ (UpperHalfPlane.ofComplex w)) = gamma • UpperHalfPlane.ofComplex w := by
    exact ht.eventually hgerm
  refine ⟨gamma,?_⟩
  filter_upwards [hnear] with w hw
  rw [oldChart_value,hw]
  rfl
end WP.V5.Spectral.FilledWeightCocycle
