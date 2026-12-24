import Papers.WP.Proof.Spectral.NormalWeakH1.SmoothSpan

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped Topology
namespace WP.V5.Spectral.NormalWeakH1
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal WP.V5.Spectral.NetLowCount
open WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- SAME weak mass/gradient family, SAME-dimension actual smooth subspace.
No minmax or spectral count is hidden in the individual density premise. -/
theorem actual_weak_family_smooth_span (hDensity : CompactWeakH1DensityTarget)
    {I : Type*} [Fintype I] (X : ProperPointedMeasured) [CompactSpace X] [ConnectedSpace X]
    (G : SmoothRealization X) (f : I→X→ℝ) (dx dy : I→ℕ→Plane→ℝ)
    (hw : ∀ i, HasWeakH1Gradient X G.toConformalRealization (f i) (dx i) (dy i))
    (hOrth : Orthonormal ℝ (fun i=>weakMassColumn X G.toConformalRealization (f i) (dx i) (dy i) (hw i)))
    (s : ℝ) (hs : 0 < s)
    (hlow : ∀ c : EuclideanSpace ℝ I,
      ‖finiteSynthesis (fun i=>weakGradientColumn X G.toConformalRealization (f i) (dx i) (dy i) (hw i)) c‖^2 ≤
        s*‖finiteSynthesis (fun i=>weakMassColumn X G.toConformalRealization (f i) (dx i) (dy i) (hw i)) c‖^2) :
    ∃ (S : Submodule ℝ C(X,ℝ)) (_ : FiniteDimensional ℝ S),
      Module.finrank ℝ S=Fintype.card I ∧
      (∀ u : S, IsSmoothRealFunction X G.toConformalRealization u.val) ∧
      ∀ u : S, (∫ x, gradientPairDensity X G.toConformalRealization u.val u.val x ∂X.measure) ≤
        (2*s)*(∫ x, (u.val x)^2 ∂X.measure) := by
  obtain ⟨phi,hsm,hm,hx,hy,hev⟩ :=
    actual_finite_family_eventually_rayleigh hDensity X G f dx dy hw hOrth s hs hlow
  obtain ⟨n,hi,hR⟩ := hev.exists
  let S := LinearMap.range (finiteSynthesis (phi n)).toLinearMap
  refine ⟨S,inferInstance,smooth_span_finrank X (phi n) (hm n) hi,?_,?_⟩
  · intro u
    obtain ⟨c,hc⟩ := u.property
    change finiteSynthesis (phi n) c=u.val at hc
    rw [←hc,smooth_synthesis_eq]
    exact smooth_finite_combination X G.toConformalRealization (phi n) (hsm n) c.ofLp
  · intro u
    obtain ⟨c,hc⟩ := u.property
    change finiteSynthesis (phi n) c=u.val at hc
    rw [←hc,←smooth_energy_synthesis X G.toConformalRealization (phi n) (hsm n) (hx n) (hy n) c,
      ←smooth_mass_norm_sq X (phi n) (hm n) c]
    exact hR c

/-- Normal weak-H1 low-family bound. Smoothing is proved on the SAME
functions, measure and metric; only the two displayed ordinary inputs remain. -/
theorem normal_weak_low_family_bound
    (hDensity : CompactWeakH1DensityTarget) (hLocal : UniformLocalAnalysisTarget)
    (K eps : ℝ) (hK : 0 ≤ K) (heps : 0 < eps) :
    ∃ C s0 : ℝ, 0 < C ∧ 0 < s0 ∧
      ∀ (X : ProperPointedMeasured) [CompactSpace X] [ConnectedSpace X]
        (G : SmoothRealization X),
        (∀ i z, letI := G.charts
          z∈(G.atlas.chart i).target → |localCurvature G.weight i z| ≤ K) →
        (letI := G.charts; ENNReal.ofReal eps < globalInjectivityRadius G.weight) →
        ∀ {I : Type} [Fintype I] (f : I→X→ℝ) (dx dy : I→ℕ→Plane→ℝ)
          (hw : ∀ i, HasWeakH1Gradient X G.toConformalRealization (f i) (dx i) (dy i)),
          Orthonormal ℝ (fun i=>weakMassColumn X G.toConformalRealization (f i) (dx i) (dy i) (hw i)) →
          ∀ s∈Ioc (0:ℝ) s0,
            (∀ c : EuclideanSpace ℝ I,
              ‖finiteSynthesis (fun i=>weakGradientColumn X G.toConformalRealization (f i) (dx i) (dy i) (hw i)) c‖^2 ≤
                s*‖finiteSynthesis (fun i=>weakMassColumn X G.toConformalRealization (f i) (dx i) (dy i) (hw i)) c‖^2) →
            ((Fintype.card I-1:ℕ):ℝ) ≤ C*(X.measure univ).toReal*Real.sqrt s := by
  obtain ⟨C,t0,hC,ht0,hB⟩ := normal_low_subspace_area_bound hLocal K eps hK heps
  refine ⟨C*Real.sqrt 2,t0/2,by positivity,by positivity,?_⟩
  intro X _ _ G hcurv hinj I _ f dx dy hw hOrth s hs hlow
  obtain ⟨S,hfd,hcard,hsm,hR⟩ := actual_weak_family_smooth_span hDensity X G f dx dy hw hOrth s hs.1 hlow
  let := hfd
  have hh := hB X G hcurv hinj S hsm (2*s) ⟨by linarith [hs.1],by linarith [hs.2]⟩ hR
  rw [hcard] at hh
  convert hh using 1
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring

end WP.V5.Spectral.NormalWeakH1
