import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalVariationCalculus

/-! The conserved energy and Gauss variation derivative for the actual normal exponential. -/

noncomputable section
set_option autoImplicit false
open Filter Function Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

/-- The actual exponential variation in an original chart, with the actual
velocity seed in the chart chosen at the basepoint. -/
def originalNormalVariation (p : M) (v u : ℂ) (i : ℕ) (x : ℝ × ℝ) : ℂ :=
  (A.chart i) (exponential w p (x.1 • (v + x.2 • u)))

/-- Every time slice at a fixed transverse parameter is the original
complete geodesic with the indicated initial velocity. -/
theorem initialGeodesic_original_exponential_line (hComplete : GeodesicallyComplete w)
    (p : M) (v : ℂ) :
    InitialGeodesic w p v (fun t : ℝ ↦ exponential w p (t • v)) := by
  obtain ⟨γ, hγ, _⟩ := hComplete p v
  rw [show (fun t : ℝ ↦ exponential w p (t • v)) = γ from
    funext (exponential_smul_eq_geodesic w hComplete hγ)]
  exact hγ

variable [IsManifold 𝓘(ℂ, ℂ) ω M]

/-- The time partial of the actual normal variation computes the velocity
in the original chart of the corresponding complete geodesic. -/
theorem original_variation_timeDerivative {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r)
    (i : ℕ) {v u : ℂ} {t s : ℝ}
    (hv : t • (v + s • u) ∈ (tangentBall w p r : Set ℂ))
    (hp : exponential w p (t • (v + s • u)) ∈ (A.chart i).source) :
    variationTimeDerivative (originalNormalVariation w p v u i) (t, s) =
      fderiv ℝ (fun a : ℝ ↦ originalNormalVariation w p v u i (a, s)) t 1 := by
  have hZ : ContDiffAt ℝ ∞ (originalNormalVariation w p v u i) (t, s) :=
    contDiffAt_original_exponential_variation w h i hv hp
  have hD := (hasDerivAt_variationTime (hZ.differentiableAt (by simp))).hasFDerivAt.fderiv
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L 1) hD).symm

/-- The squared speed of every actual geodesic in the variation is its
original initial squared physical speed. -/
theorem original_variation_squared_speed (hComplete : GeodesicallyComplete w)
    (hw : SmoothWeight M w) {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r)
    (i : ℕ) {v u : ℂ} {t s : ℝ}
    (hv : t • (v + s • u) ∈ (tangentBall w p r : Set ℂ))
    (hp : exponential w p (t • (v + s • u)) ∈ (A.chart i).source) :
    w.weight i (originalNormalVariation w p v u i (t, s)) *
      ‖variationTimeDerivative (originalNormalVariation w p v u i) (t, s)‖ ^ 2 =
        pointWeight w p * ‖v + s • u‖ ^ 2 := by
  let γ (a : ℝ) := exponential w p (a • (v + s • u))
  have hγ := initialGeodesic_original_exponential_line w hComplete p (v + s • u)
  have hC : IsC1Curve A γ := ⟨hγ.1.1, fun j ↦ (hγ.1.2 j).1.of_le (by simp)⟩
  have hSpeed := initialGeodesic_curveSpeed_eq w hγ hw t
  rw [curveSpeed_eq_in_chart w hC hp] at hSpeed
  unfold coordinateSpeed at hSpeed
  rw [original_variation_timeDerivative w h i hv hp]
  change w.weight i ((A.chart i) (γ t)) * ‖fderiv ℝ ((A.chart i) ∘ γ) t 1‖ ^ 2 =
    pointWeight w p * ‖v + s • u‖ ^ 2
  have he := congrArg (fun x : ℝ ↦ x ^ 2) hSpeed
  have hPos : 0 ≤ w.weight i ((A.chart i) (γ t)) :=
    (w.positive i _ ((A.chart i).map_source hp)).le
  simpa only [mul_pow, Real.sq_sqrt hPos, Real.sq_sqrt (pointWeight_pos w p).le] using he

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
/-- Around a point in a normal ball and an endpoint chart, both domain conditions
persist in the two parameters of the actual original variation. -/
theorem eventually_original_variation_mem {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r)
    (i : ℕ) {v u : ℂ} {t s : ℝ}
    (hv : t • (v + s • u) ∈ (tangentBall w p r : Set ℂ))
    (hp : exponential w p (t • (v + s • u)) ∈ (A.chart i).source) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 (t, s),
      x.1 • (v + x.2 • u) ∈ (tangentBall w p r : Set ℂ) ∧
      exponential w p (x.1 • (v + x.2 • u)) ∈ (A.chart i).source := by
  let F : ℝ × ℝ → ℂ := fun x ↦ x.1 • (v + x.2 • u)
  have hF : Continuous F :=
    continuous_fst.smul (continuous_const.add (continuous_snd.smul continuous_const))
  have hU := (tangentBall w p r).isOpen.mem_nhds hv
  have hExp := (h.2.1.continuousAt hU).comp
    (x := (t, s)) hF.continuousAt
  exact (hF.continuousAt.eventually_mem hU).and
    (hExp.eventually_mem ((A.chart i).open_source.mem_nhds hp))

/-- The exact chart geodesic equation holds for the time partial of the
genuine smooth original exponential variation. -/
theorem hasDerivAt_original_variation_timeDerivative (hComplete : GeodesicallyComplete w)
    {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r) (i : ℕ) {v u : ℂ} {t s : ℝ}
    (hv : t • (v + s • u) ∈ (tangentBall w p r : Set ℂ))
    (hp : exponential w p (t • (v + s • u)) ∈ (A.chart i).source) :
    let Z := originalNormalVariation w p v u i
    HasDerivAt (fun a ↦ variationTimeDerivative Z (a, s))
      (geodesicAcceleration w i (Z (t, s)) (variationTimeDerivative Z (t, s))) t := by
  intro Z
  let e := A.chart i
  let γ (a : ℝ) := exponential w p (a • (v + s • u))
  let V (a : ℝ) := fderiv ℝ (e ∘ γ) a 1
  have hγ := initialGeodesic_original_exponential_line w hComplete p (v + s • u)
  have hOpen : IsOpen (γ ⁻¹' e.source) := e.open_source.preimage hγ.1.1
  have hz : ContDiffAt ℝ ∞ (e ∘ γ) t :=
    ((hγ.1.2 i).1 t hp).contDiffAt (hOpen.mem_nhds hp)
  have hV : DifferentiableAt ℝ V t :=
    ((hz.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hEquation : fderiv ℝ V t 1 = geodesicAcceleration w i (Z (t, s)) (V t) :=
    (hγ.1.2 i).2 t hp
  have hV' : HasDerivAt V (geodesicAcceleration w i (Z (t, s)) (V t)) t := by
    rw [← hEquation]
    exact hV.hasFDerivAt.hasDerivAt
  have hEq : variationTimeDerivative Z (t, s) = V t :=
    original_variation_timeDerivative w h i hv hp
  rw [hEq]
  apply hV'.congr_of_eventuallyEq
  have hLine : ContinuousAt (fun a : ℝ ↦ (a, s)) t :=
    (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [hLine.tendsto.eventually (eventually_original_variation_mem w h i hv hp)]
    with a ha
  exact original_variation_timeDerivative w h i ha.1 ha.2

/-- The true Gauss variation pairing has exactly the constant rate given by
the inner product of the two actual initial velocities. -/
theorem hasDerivAt_original_variation_gauss_pair (hComplete : GeodesicallyComplete w)
    (hw : SmoothWeight M w) {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r)
    (i : ℕ) {v u : ℂ} {t s : ℝ}
    (hv : t • (v + s • u) ∈ (tangentBall w p r : Set ℂ))
    (hp : exponential w p (t • (v + s • u)) ∈ (A.chart i).source) :
    let Z := originalNormalVariation w p v u i
    HasDerivAt (fun a ↦ w.weight i (Z (a, s)) *
      ⟪variationTimeDerivative Z (a, s), variationTransverseDerivative Z (a, s)⟫_ℝ)
      (pointWeight w p * ⟪v + s • u, u⟫_ℝ) t := by
  intro Z
  let e := A.chart i
  have hZ : ContDiffAt ℝ ∞ Z (t, s) :=
    contDiffAt_original_exponential_variation w h i hv hp
  have hz : Z (t, s) ∈ e.target := e.map_source hp
  have hW : DifferentiableAt ℝ (w.weight i) (Z (t, s)) :=
    ((hw i _ hz).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hLine : HasDerivAt (fun a : ℝ ↦ v + a • u) u s := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const u).const_add v
  have hE := hLine.norm_sq.const_mul (pointWeight w p)
  have hLine' : ContinuousAt (fun a : ℝ ↦ (t, a)) s :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hEq : (fun a ↦ w.weight i (Z (t, a)) * ‖variationTimeDerivative Z (t, a)‖ ^ 2)
      =ᶠ[𝓝 s] (fun a ↦ pointWeight w p * ‖v + a • u‖ ^ 2) := by
    filter_upwards [hLine'.tendsto.eventually (eventually_original_variation_mem w h i hv hp)]
      with a ha
    exact original_variation_squared_speed w hComplete hw h i ha.1 ha.2
  have hG := hasDerivAt_gauss_variation_of_energy w i hZ hW (w.positive i _ hz)
    (hasDerivAt_original_variation_timeDerivative w hComplete h i hv hp)
    (hE.congr_of_eventuallyEq hEq)
  convert hG using 1
  ring

end WP.V5.Geometry.ConformalNormal.MetricConstruction
