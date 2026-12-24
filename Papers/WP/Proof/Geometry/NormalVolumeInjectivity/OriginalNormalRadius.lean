import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.SharpOriginalExponential

/-! Gluing the actual smooth local inverses on an injective velocity disk. -/

noncomputable section
set_option autoImplicit false
open Filter Function IsManifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] {A : CountableAtlas M} (w : AtlasWeight M A)

/-- The actual chartwise regularity gives smoothness into the original
underlying real conformal manifold. -/
theorem contMDiffAt_original_exponential (hw : SmoothWeight M w) (p : M) (x : ℂ) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (exponential w p) x := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M :=
    WP.V5.Spectral.NormalWeakH1.isManifold_real_of_complex_analytic
  let E := exponential w p
  let i := chartIndex A (E x)
  let e := A.chart i
  let F := e ∘ E
  have hSrc : E x ∈ e.source := chartIndex_mem A _
  obtain ⟨hNear, hS⟩ := original_exponential_smooth_in_chart w hw p x i hSrc
  have hMax : e ∈ maximalAtlas 𝓘(ℝ, ℂ) ∞ M :=
    IsManifold.subset_maximalAtlas (A.mem_atlas i)
  have hChart : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm (F x) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hMax).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hSrc))
  apply (hChart.comp x hS.contMDiffAt).congr_of_eventuallyEq
  filter_upwards [hNear] with y hy
  exact (e.left_inv hy).symm

/-- Each sub-conjugate original velocity has an actual smooth local inverse,
on an open partial homeomorphism supported in any given open neighborhood. -/
private theorem exists_original_exponential_smooth_inverse (hw : SmoothWeight M w)
    (hComplete : GeodesicallyComplete w) {K : ℝ} (hK : 0 < K)
    (hCurv : ∀ q, |gaussianCurvature w q| ≤ K) (p : M) (x : ℂ)
    (hShort : Real.sqrt K * (Real.sqrt (pointWeight w p) * ‖x‖) < Real.pi)
    {B : Set ℂ} (hB : IsOpen B) (hx : x ∈ B) :
    ∃ G : OpenPartialHomeomorph ℂ M, x ∈ G.source ∧ G.source ⊆ B ∧
      EqOn (exponential w p) G G.source ∧
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G.symm (exponential w p x) := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M :=
    WP.V5.Spectral.NormalWeakH1.isManifold_real_of_complex_analytic
  let E := exponential w p
  let i := chartIndex A (E x)
  let e := A.chart i
  let F := e ∘ E
  have hSrc : E x ∈ e.source := chartIndex_mem A _
  have hSmooth : ContDiffAt ℝ ∞ F x := (original_exponential_smooth_in_chart w hw p x i hSrc).2
  obtain ⟨L, hL⟩ := exists_original_exponential_derivative_equiv w hw hComplete hK hCurv p x hShort
  have hN : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let g := hSmooth.toOpenPartialHomeomorph F hL hN
  let C := g.trans e.symm
  let S := B ∩ E ⁻¹' e.source
  have hS : IsOpen S := hB.inter (e.open_source.preimage (continuous_original_exponential w hw p))
  let G := C.restrOpen S hS
  have hG : x ∈ G.source := by
    change x ∈ C.source ∩ S
    refine ⟨?_, hx, hSrc⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hSmooth.mem_toOpenPartialHomeomorph_source hL hN, e.map_source hSrc⟩
  refine ⟨G, hG, fun y hy => (show y ∈ C.source ∩ S from hy).2.1, ?_, ?_⟩
  · intro y hy
    have hEnd : E y ∈ e.source := (show y ∈ C.source ∩ S from hy).2.2
    exact (e.left_inv hEnd).symm
  · have hInv : ContDiffAt ℝ ∞ g.symm (F x) := hSmooth.to_localInverse hL hN
    have hMax : e ∈ maximalAtlas 𝓘(ℝ, ℂ) ∞ M :=
      IsManifold.subset_maximalAtlas (A.mem_atlas i)
    have hChart : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e (E x) :=
      (contMDiffOn_of_mem_maximalAtlas hMax).contMDiffAt (e.open_source.mem_nhds hSrc)
    exact hInv.contMDiffAt.comp (E x) hChart

/-- Injectivity on a disk below the curvature comparison threshold implies
the exact original smooth normal-radius predicate. -/
theorem original_isNormalRadius_of_injective (hw : SmoothWeight M w)
    (hComplete : GeodesicallyComplete w) {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hThreshold : Real.sqrt K * r < Real.pi) (hCurv : ∀ q, |gaussianCurvature w q| ≤ K) (p : M)
    (hInj : InjOn (exponential w p) (tangentBall w p r)) : IsNormalRadius w p r := by
  classical
  let E := exponential w p
  let B := tangentBall w p r
  have hLoc (x : ℂ) (hx : x ∈ B) :
      ∃ G : OpenPartialHomeomorph ℂ M, x ∈ G.source ∧ G.source ⊆ B ∧
        EqOn E G G.source ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G.symm (E x) := by
    have hx' := (mem_tangentBall_iff_physical_norm w p r x).mp hx
    exact exists_original_exponential_smooth_inverse w hw hComplete hK hCurv p x
      ((mul_lt_mul_of_pos_left hx' (Real.sqrt_pos.mpr hK)).trans hThreshold) B.isOpen hx
  have hV : IsOpen (E '' B) := isOpen_iff_mem_nhds.mpr fun q hq => by
    obtain ⟨x, hx, rfl⟩ := hq
    obtain ⟨G, hxG, hGB, hEq, _⟩ := hLoc x hx
    have hTarget : G.target ⊆ E '' B := by
      intro y hy
      have hSource := G.map_target hy
      exact ⟨G.symm y, hGB hSource, (hEq hSource).trans (G.right_inv hy)⟩
    have hqG : E x ∈ G.target := (hEq hxG).symm ▸ G.map_source hxG
    exact Filter.mem_of_superset (G.open_target.mem_nhds hqG) hTarget
  let V : TopologicalSpace.Opens M := ⟨E '' B, hV⟩
  let f (x : B) : V := ⟨E x, ⟨x, x.2, rfl⟩⟩
  have hf : Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (hInj x.2 y.2 (congrArg Subtype.val h))
    · intro q
      obtain ⟨x, hx, hq⟩ := q.2
      exact ⟨⟨x, hx⟩, Subtype.ext hq⟩
  let F := Equiv.ofBijective f hf
  have hForw : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (F : B → V) := by
    apply (ContMDiff.subtypeVal_comp_iff V (F : B → V)).mp
    intro x
    exact contMDiffAt_subtype_iff.mpr (contMDiffAt_original_exponential w hw p x)
  have hInv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (F.symm : V → B) := by
    apply (ContMDiff.subtypeVal_comp_iff B (F.symm : V → B)).mp
    intro q
    let x := F.symm q
    obtain ⟨G, hxG, hGB, hEq, hSmooth⟩ := hLoc x x.2
    have hqx : E x = q := congrArg Subtype.val (F.apply_symm_apply q)
    have hqG : (q : M) ∈ G.target := hqx ▸ ((hEq hxG).symm ▸ G.map_source hxG)
    have hGAt : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : V => G.symm y) q :=
      contMDiffAt_subtype_iff.mpr (hqx ▸ hSmooth)
    apply hGAt.congr_of_eventuallyEq
    have hNear : ∀ᶠ y : V in 𝓝 q, (y : M) ∈ G.target :=
      continuous_subtype_val.continuousAt.eventually_mem (G.open_target.mem_nhds hqG)
    filter_upwards [hNear] with y hy
    have hGY : G.symm y ∈ G.source := G.map_target hy
    exact hInj (F.symm y).2 (hGB hGY)
      ((congrArg Subtype.val (F.apply_symm_apply y)).trans ((hEq hGY).trans (G.right_inv hy)).symm)
  exact ⟨hr, V, ⟨F, hForw, hInv⟩, fun _ => rfl⟩

/-- Lower readout in the literal original radius from sub-conjugate
injectivity of the original exponential. -/
theorem le_original_injectivityRadius_of_injective (hw : SmoothWeight M w)
    (hComplete : GeodesicallyComplete w) {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hThreshold : Real.sqrt K * r < Real.pi) (hCurv : ∀ q, |gaussianCurvature w q| ≤ K) (p : M)
    (hInj : InjOn (exponential w p) (tangentBall w p r)) :
    ENNReal.ofReal r ≤ injectivityRadius w p :=
  le_sSup ⟨r, rfl, original_isNormalRadius_of_injective w hw hComplete hK hr hThreshold hCurv p hInj⟩

end WP.V5.Geometry.ConformalNormal.MetricConstruction
