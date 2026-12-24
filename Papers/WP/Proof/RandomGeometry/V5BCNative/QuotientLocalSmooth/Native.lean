import Papers.WP.Proof.RandomGeometry.V5BCNative.QuotientLocalSmooth.OpenIsometry

/-! Actual native PSL open isometry lifted through the SAME supplied SL
quotients. The distance hypothesis is the literal original quotientDistance,
not a free metric or an added paper conclusion. Native charts are exactly
the previously proved supplied-l atlas; no classical lift is chosen in DATA. -/
noncomputable section
set_option maxHeartbeats 2000000
open Set Metric Filter Topology
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff
namespace WP.V5.Brownian.BC.QuotientLocalSmooth
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Task2.CriticalMoving.Joint NativePuncturedAtlas
attribute [local instance] NativePuncturedAtlas.liftDiscrete NativePuncturedAtlas.liftFree

lemma native_partial_isometry_smooth (Γ Δ : SurfaceGroup)
    (lΓ : SL2Lift (Deck Γ)) (lΔ : SL2Lift (Deck Δ)) :
    letI := nativeChartedSpace Γ lΓ
    letI := nativeChartedSpace Δ lΔ
    ∀ f : OpenPartialHomeomorph (OrbitSurface Γ) (OrbitSurface Δ),
      (∀ x∈f.source,∀ y∈f.source,
        quotientDistance Δ (f x) (f y)=quotientDistance Γ x y) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source := by
  let := nativeChartedSpace Γ lΓ
  let := nativeChartedSpace Δ lΔ
  let : IsManifold 𝓘(ℝ, ℂ) ω (OrbitSurface Γ) := nativeRealAnalytic Γ lΓ
  let : IsManifold 𝓘(ℝ, ℂ) ω (OrbitSurface Δ) := nativeRealAnalytic Δ lΔ
  intro f hf p hp
  let L := liftHomeomorph Γ lΓ
  let R := liftHomeomorph Δ lΔ
  let P := (L.toOpenPartialHomeomorph.trans f).trans R.symm.toOpenPartialHomeomorph
  have hPi : Isometry (fun x : P.source => P x.val) := by
    apply Isometry.of_dist_eq
    intro x y
    have hx : L x.val∈f.source := x.property.1.2
    have hy : L y.val∈f.source := y.property.1.2
    change dist (R.symm (f (L x.val))) (R.symm (f (L y.val)))=dist x.val y.val
    rw [lift_distance Δ lΔ,lift_distance Γ lΓ]
    have hRx : liftEquiv Δ lΔ (R.symm (f (L x.val)))=f (L x.val) := R.apply_symm_apply _
    have hRy : liftEquiv Δ lΔ (R.symm (f (L y.val)))=f (L y.val) := R.apply_symm_apply _
    rw [hRx,hRy]
    exact hf (L x.val) hx (L y.val) hy
  have hpP : L.symm p∈P.source := by
    refine ⟨⟨Set.mem_univ _,?_⟩,Set.mem_univ _⟩
    change L (L.symm p)∈f.source
    rw [L.apply_symm_apply]
    exact hp
  have hP := (quotient_partial_isometry_smooth lΓ.group lΔ.group P hPi
    (L.symm p) hpP).contMDiffAt (P.open_source.mem_nhds hpP)
  have hL := (nativeLift_inverse_real_analytic Γ lΓ p).of_le
    (show (∞ : ℕ∞ω)≤ω from le_top)
  have hR := (nativeLift_real_analytic Δ lΔ (P (L.symm p))).of_le
    (show (∞ : ℕ∞ω)≤ω from le_top)
  have hh := hR.comp p (hP.comp p hL)
  have he : (R ∘ P ∘ L.symm : OrbitSurface Γ → OrbitSurface Δ)=f := by
    funext z
    change R (R.symm (f (L (L.symm z))))=f z
    rw [L.apply_symm_apply,R.apply_symm_apply]
  rw [he] at hh
  exact hh.contMDiffWithinAt


lemma native_partial_isometry_smooth_both (Γ Δ : SurfaceGroup)
    (lΓ : SL2Lift (Deck Γ)) (lΔ : SL2Lift (Deck Δ)) :
    letI := nativeChartedSpace Γ lΓ
    letI := nativeChartedSpace Δ lΔ
    ∀ f : OpenPartialHomeomorph (OrbitSurface Γ) (OrbitSurface Δ),
      (∀ x∈f.source,∀ y∈f.source,
        quotientDistance Δ (f x) (f y)=quotientDistance Γ x y) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target := by
  let := nativeChartedSpace Γ lΓ
  let := nativeChartedSpace Δ lΔ
  intro f hf
  refine ⟨native_partial_isometry_smooth Γ Δ lΓ lΔ f hf,?_⟩
  apply native_partial_isometry_smooth Δ Γ lΔ lΓ f.symm
  intro x hx y hy
  have hh := hf (f.symm x) (f.symm.map_source hx) (f.symm y) (f.symm.map_source hy)
  simpa only [f.right_inv hx,f.right_inv hy] using hh.symm

end WP.V5.Brownian.BC.QuotientLocalSmooth
