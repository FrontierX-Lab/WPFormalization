import Papers.WP.Proof.Local.PlanarChartDistortion
import Papers.WP.Proof.Geometry.ActualCuspCutoff.SphericalTriangleGraph
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalMetricBall
import Vendor.Uniformization.Surface.Dichotomy
/-! Uniform local estimates for a conformal chart of a punctured sphere. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology Manifold ContDiff

namespace WP.V5.Spectral.PlanarCutoffs.LocalDistortion
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {X : ProperPointedMeasured} (g : SmoothRealization X)

private theorem punctured_sphere_homeomorph
    (hs : Nonempty (X ≃ₜ WP.Topology.StandardOrientable.model 0 0)) (c : X) :
    Nonempty (({c}ᶜ : Set X) ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨P⟩ := hs
  let E := P.trans WP.Topology.StandardOrientable.sphereModelHomeomorph
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let H := stereographic' 2 (E c)
  have h₁ : H.source = {E c}ᶜ := stereographic'_source (E c)
  have h₂ : H.target = univ := stereographic'_target (E c)
  let A : ({c}ᶜ : Set X) ≃ₜ H.source :=
    E.subtype (by intro x; rw [h₁]; simp [E.injective.eq_iff])
  exact ⟨A.trans (H.toHomeomorphSourceTarget.trans
    ((Homeomorph.setCongr h₂).trans (Homeomorph.Set.univ _)))⟩

/-- A plane coordinate on the complement of the chosen point. Its value
at the deleted point plays no role. -/
def PuncturedChart (c : X) (f : X → ℂ) : Prop :=
  letI := g.charts
  InjOn f {c}ᶜ ∧
    (∀ U : Set X, U ⊆ {c}ᶜ → IsOpen U → IsOpen (f '' U)) ∧
    ∀ p : X, p ≠ c → ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 f p

theorem exists_punctured_chart (hs : Nonempty (X ≃ₜ WP.Topology.StandardOrientable.model 0 0))
    (c : X) : ∃ f : X → ℂ, PuncturedChart g c f := by
  classical
  let _ := g.charts
  let _ := g.analytic
  let _ : IsManifold 𝓘(ℂ, ℂ) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ω)
  let U : TopologicalSpace.Opens X := ⟨{c}ᶜ, isClosed_singleton.isOpen_compl⟩
  obtain ⟨E⟩ := punctured_sphere_homeomorph hs c
  let H : U ≃ₜ EuclideanSpace ℝ (Fin 2) := E
  let _ : SimplyConnectedSpace U := H.toHomotopyEquiv.simplyConnectedSpace
  have hn : ¬ CompactSpace U := fun h =>
    (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace (EuclideanSpace ℝ (Fin 2))))
      H.compactSpace
  obtain ⟨ψ, hψ, hψi⟩ := Uniformization.exists_uniformizer hn
  obtain ⟨D, ⟨φ⟩⟩ := Uniformization.exists_diffeomorph_opens_of_injective hψ hψi
  let f : X → ℂ := fun p => if hp : p ∈ U then φ ⟨p, hp⟩ else 0
  have hf (p : U) : f p = (φ p).val := by simp [f, p.property]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro p hp q hq he
    have hh : (φ ⟨p, hp⟩).val = (φ ⟨q, hq⟩).val :=
      (hf ⟨p, hp⟩).symm.trans (he.trans (hf ⟨q, hq⟩))
    exact congrArg Subtype.val (φ.injective (Subtype.ext hh))
  · intro S hS ho
    have he : f '' S = Subtype.val '' (φ '' (Subtype.val ⁻¹' S : Set U)) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨φ ⟨p, hS hp⟩, ⟨⟨p, hS hp⟩, hp, rfl⟩, (hf ⟨p, hS hp⟩).symm⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p.val, hp, hf p⟩
    rw [he]
    exact D.isOpen.isOpenMap_subtype_val _ (φ.toHomeomorph.isOpenMap _
      (ho.preimage continuous_subtype_val))
  · intro p hp
    let a : U := ⟨p, hp⟩
    apply (contMDiffAt_subtype_iff (U := U) (x := a) (f := f)).mp
    rw [show (fun x : U => f x) = (Subtype.val ∘ φ) from funext hf]
    exact (contMDiff_subtype_val.comp φ.contMDiff a).of_le (by simp)

private def similarity (a : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ

private lemma similarity_det (a : ℂ) : (similarity a).det = ‖a‖ ^ 2 := by
  simp [similarity, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]

private lemma similarity_apply (a z : ℂ) : similarity a z = z * a := rfl

private lemma det_comp (P Q : ℂ →L[ℝ] ℂ) : (P.comp Q).det = P.det * Q.det :=
  LinearMap.det_comp P.toLinearMap Q.toLinearMap

private lemma distortion_comp {F P : ℂ → ℂ} {a z : ℂ}
    (hF : ContDiffAt ℝ 1 F (similarity a z)) (hP : ContDiffAt ℂ 1 P (F (similarity a z)))
    (hd : ∀ v : ℂ, ‖fderiv ℝ F (similarity a z) v‖ ^ 2 ≤
      9 / 2 * |(fderiv ℝ F (similarity a z)).det| * ‖v‖ ^ 2) (v : ℂ) :
    let H := P ∘ F ∘ similarity a
    ‖fderiv ℝ H z v‖ ^ 2 ≤ 9 / 2 * |(fderiv ℝ H z).det| * ‖v‖ ^ 2 := by
  let b := deriv P (F (similarity a z))
  have hb : HasFDerivAt P (similarity b) (F (similarity a z)) :=
    (hP.differentiableAt one_ne_zero).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have he := hb.comp z (((hF.differentiableAt one_ne_zero).hasFDerivAt).comp z
    (similarity a).hasFDerivAt)
  intro H
  unfold H
  rw [he.fderiv, det_comp, det_comp, similarity_det, similarity_det, abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg ‖b‖), abs_of_nonneg (sq_nonneg ‖a‖),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    similarity_apply b, norm_mul, mul_pow]
  have h := mul_le_mul_of_nonneg_right (hd (similarity a v)) (sq_nonneg ‖b‖)
  rw [similarity_apply a v, norm_mul, mul_pow] at h
  rw [similarity_apply a v]
  exact h.trans_eq (by ring)

set_option maxHeartbeats 800000 in
-- Real and complex differential compositions share the normal exponential below.
private lemma chart_normal_estimate {c o : X} {f : X → ℂ} (hf : PuncturedChart g c f)
    {K R r : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hRr : R < r) (hsmall : K * R ^ 2 ≤ 1 / 4)
    (hcurv : letI := g.charts
      ∀ i z, z ∈ (g.atlas.chart i).target → |localCurvature g.weight i z| ≤ K)
    (hn : letI := g.charts; IsNormalRadius g.weight o r)
    {a z : ℂ} (hp : letI := g.charts; exponential g.weight o (similarity a z) ≠ c)
    (hv : letI := g.charts; Real.sqrt (pointWeight g.weight o) * ‖similarity a z‖ ≤ R) :
    letI := g.charts
    let H := f ∘ exponential g.weight o ∘ similarity a
    ContDiffAt ℝ 1 H z ∧ (similarity a z ≠ 0 → ∀ v : ℂ,
      ‖fderiv ℝ H z v‖ ^ 2 ≤ 9 / 2 * |(fderiv ℝ H z).det| * ‖v‖ ^ 2) := by
  let _ := g.charts
  let _ := g.analytic
  let _ : IsManifold 𝓘(ℂ, ℂ) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ω)
  let E := exponential g.weight o
  let x := similarity a z
  let i := chartIndex g.atlas (E x)
  let e := g.atlas.chart i
  let F := e ∘ E
  let P := f ∘ e.symm
  have hsrc : E x ∈ e.source := chartIndex_mem _ _
  have ht : x ∈ (tangentBall g.weight o r : Set ℂ) :=
    (mem_tangentBall_iff_physical_norm _ _ _ _).mpr (hv.trans_lt hRr)
  have hF : ContDiffAt ℝ 1 F x :=
    (contDiffAt_original_exponential_chart g.weight hn i ht hsrc).of_le (by simp)
  have hP : ContDiffAt ℂ 1 P (F x) := by
    have hme : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 X :=
      IsManifold.subset_maximalAtlas (g.atlas.mem_atlas i)
    have he := (contMDiffOn_symm_of_mem_maximalAtlas hme).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hsrc))
    have hfp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 f (e.symm (e (E x))) := by
      rw [e.left_inv hsrc]
      exact hf.2.2 _ hp
    exact contMDiffAt_iff_contDiffAt.mp (hfp.comp _ he)
  have heq : f ∘ E ∘ similarity a =ᶠ[𝓝 z] P ∘ F ∘ similarity a := by
    have hE : ContinuousAt E x := (IsNormalRadius.smoothExponentialRadius g.weight hn).2.1
      |>.continuousAt ((tangentBall g.weight o r).isOpen.mem_nhds ht)
    filter_upwards [(hE.comp (x := z) (f := similarity a) (similarity a).continuous.continuousAt)
      (e.open_source.mem_nhds hsrc)] with t ht'
    exact congrArg f (e.left_inv ht').symm
  constructor
  · exact ((hP.restrict_scalars ℝ).comp z
      (hF.comp z (similarity a).contDiff.contDiffAt)).congr_of_eventuallyEq heq
  intro hx v
  rw [heq.fderiv_eq]
  apply distortion_comp hF hP _ v
  intro u
  have h := original_exponential_area_and_energy_comparison g.weight g.complete_geodesics
    g.smooth hn hR hRr hK hsmall hcurv i hx hv hsrc
  apply le_of_mul_le_mul_left _
    (g.weight.positive i (e (E x)) (e.map_source hsrc))
  have hl := h.1.1
  have hu := (h.2 u).2
  change pointWeight g.weight o / 2 ≤ g.weight.weight i (e (E x)) * |(fderiv ℝ F x).det| at hl
  change g.weight.weight i (e (E x)) * ‖fderiv ℝ F x u‖ ^ 2 ≤
    9 / 4 * pointWeight g.weight o * ‖u‖ ^ 2 at hu
  change g.weight.weight i (e (E x)) * ‖fderiv ℝ F x u‖ ^ 2 ≤
    g.weight.weight i (e (E x)) * (9 / 2 * |(fderiv ℝ F x).det| * ‖u‖ ^ 2)
  linarith only [hu, mul_le_mul_of_nonneg_right hl (sq_nonneg ‖u‖)]

private lemma normal_rescaled_image (o : X) {r δ : ℝ} (hδ : 0 < δ)
    (hn : letI := g.charts; IsNormalRadius g.weight o r)
    {a : ℂ} (ha : letI := g.charts; Real.sqrt (pointWeight g.weight o) * ‖a‖ = δ)
    {t : ℝ} (ht : 0 < t) (htr : δ * t < r) :
    letI := g.charts
    (exponential g.weight o ∘ similarity a) '' ball 0 t = ball o (δ * t) := by
  let _ := g.charts
  have ha' : a ≠ 0 := by
    rintro rfl
    simp only [norm_zero, mul_zero] at ha
    exact hδ.ne ha
  have he (z : ℂ) : Real.sqrt (pointWeight g.weight o) * ‖similarity a z‖ = δ * ‖z‖ := by
    rw [similarity_apply, norm_mul, ← ha]
    ring
  rw [Set.image_comp, ← original_exponential_image_eq_metric_ball X g o hn
    (mul_pos hδ ht) htr]
  congr 1
  ext x
  rw [mem_tangentBall_iff_physical_norm]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [he, mul_lt_mul_iff_right₀ hδ]
    simpa only [mem_ball, dist_zero_right] using hz
  intro hx
  have hq : similarity a (x / a) = x := div_mul_cancel₀ x ha'
  refine ⟨x / a, ?_, hq⟩
  rw [mem_ball, dist_zero_right, ← mul_lt_mul_iff_right₀ hδ, ← he, hq]
  exact hx

/-- On every uniformly small normal ball away from the puncture, the
chart moves an inner point by at most a fixed multiple of the distance
to any point outside the threefold dilate. -/
theorem sphere_chart_local_bound :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (X : ProperPointedMeasured) (g : SmoothRealization X)
      (c : X) (f : X → ℂ), PuncturedChart g c f → ∀ K δ : ℝ, 0 ≤ K → 0 < δ →
      K * (2 * δ) ^ 2 ≤ 1 / 4 →
      (letI := g.charts
       ∀ i z, z ∈ (g.atlas.chart i).target → |localCurvature g.weight i z| ≤ K) →
      (letI := g.charts; ENNReal.ofReal (3 * δ) < globalInjectivityRadius g.weight) →
      ∀ o y p : X, p ≠ c → 3 * δ ≤ dist c o → 3 * δ ≤ dist p o → dist y o < δ →
        dist (f y) (f o) ≤ A * dist (f p) (f o) := by
  obtain ⟨A, hA, hweak⟩ := weak_quasisymmetry (9 / 2) (by norm_num)
  refine ⟨A, hA, ?_⟩
  intro X g c f hf K δ hK hδ hsmall hcurv hi o y p hpc hco hpo hyo
  let _ := g.charts
  let _ := g.analytic
  obtain ⟨r, hr, hn⟩ := exists_original_normal_radius_gt g.weight o hi
  let m := Real.sqrt (pointWeight g.weight o)
  have hm : 0 < m := Real.sqrt_pos.mpr (pointWeight_pos g.weight o)
  let a : ℂ := (δ / m : ℝ)
  have ha : m * ‖a‖ = δ := by
    rw [show a = ((δ / m : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (div_pos hδ hm).le, mul_div_cancel₀ _ hm.ne']
  let P := exponential g.weight o ∘ similarity a
  let F := f ∘ P
  have hP (t : ℝ) (ht : 0 < t) (ht' : t ≤ 3) : P '' ball 0 t = ball o (δ * t) :=
    normal_rescaled_image g o hδ hn ha ht (by nlinarith)
  have hp (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 2) : dist (P z) o < 3 * δ := by
    rw [mul_comm, ← mem_ball, ← hP 3 (by norm_num) le_rfl]
    exact ⟨z, closedBall_subset_ball (by norm_num : (2 : ℝ) < 3) hz, rfl⟩
  have hc (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 2) : P z ≠ c :=
    fun h => (hp z hz).not_ge (by rwa [h])
  have hv (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 2) :
      m * ‖similarity a z‖ ≤ 2 * δ := by
    rw [similarity_apply, norm_mul, mul_comm ‖z‖, ← mul_assoc, ha, mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa [mem_closedBall] using hz) hδ.le
  have hF (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 2) :
      ContDiffAt ℝ 1 F z ∧ (z ≠ 0 → ∀ v : ℂ, ‖fderiv ℝ F z v‖ ^ 2 ≤
        9 / 2 * |(fderiv ℝ F z).det| * ‖v‖ ^ 2) := by
    have h := chart_normal_estimate g hf hK (by positivity : 0 ≤ 2 * δ) (by linarith)
      hsmall hcurv hn (hc z hz) (hv z hz)
    exact ⟨h.1, fun hz' => h.2 (mul_ne_zero hz' (by
      exact Complex.ofReal_ne_zero.mpr (div_pos hδ hm).ne' : a ≠ 0))⟩
  have hinj : InjOn F (closedBall 0 2) := by
    intro z hz w hw he
    have hzw : P z = P w := hf.1 (hc z hz) (hc w hw) he
    obtain ⟨_, _, _, _, _, hl, _⟩ := exists_original_normal_inverse g.weight hn
    have ht (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) 2) :
        similarity a u ∈ (tangentBall g.weight o r : Set ℂ) :=
      (mem_tangentBall_iff_physical_norm _ _ _ _).mpr ((hv u hu).trans_lt (by linarith))
    have he' := hl.injOn (ht z hz) (ht w hw) hzw
    exact mul_right_cancel₀ (show a ≠ 0 from
      Complex.ofReal_ne_zero.mpr (div_pos hδ hm).ne') he'
  have hopen (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) : IsOpen (F '' ball 0 t) := by
    rw [show F = f ∘ P from rfl, Set.image_comp, hP t (by linarith [ht.1]) (by linarith [ht.2])]
    apply hf.2.1 _ _ isOpen_ball
    intro x hx h
    change x = c at h
    rw [h, mem_ball] at hx
    nlinarith [ht.2]
  have hw : f p ∉ F '' closedBall 0 2 := by
    rintro ⟨z, hz, he⟩
    have h : P z = p := hf.1 (hc z hz) hpc he
    exact (hp z hz).not_ge (by rwa [h])
  have hy : y ∈ P '' ball 0 1 := by
    rw [hP 1 (by norm_num) (by norm_num), mul_one]
    exact mem_ball.mpr hyo
  obtain ⟨z, hz, he⟩ := hy
  have he₀ : P 0 = o := by simp [P, original_exponential_zero g.weight g.complete_geodesics]
  have h := hweak F (fun t ht => (hF t ht).1) hinj hopen
    (fun t ht => (hF t ht).2) (f p) hw z (ball_subset_closedBall hz)
  simpa only [F, Function.comp_apply, he, he₀] using h

end WP.V5.Spectral.PlanarCutoffs.LocalDistortion
