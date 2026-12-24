import Papers.WP.Proof.RandomGeometry.V5BCNative.SmoothNativeBalls.OpenSubset

/-! A SAME larger rooted native closed-ball isometry supplies an actual
ambient open comparison, smooth both ways in the original supplied-l atlases.
No Borel choice or orientation/PSL conclusion is added. -/
noncomputable section
open Set Metric Filter Topology
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff NNReal
namespace WP.V5.Brownian.BC.SmoothNativeBalls
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open NativePuncturedAtlas QuotientLocalSmooth PhysicalOpenMargin

lemma native_closedBall_open_extension (Γ Δ : SurfaceGroup)
    (hΓ : QuotientGeometrySpecification Γ) (hΔ : QuotientGeometrySpecification Δ)
    (x : OrbitSurface Γ) (y : OrbitSurface Δ) (s : ℝ) (hs : 0 < s) :
    letI := metricSpaceFromSpecification Γ hΓ
    letI := metricSpaceFromSpecification Δ hΔ
    ∀ (e : closedBall x s ≃ᵢ closedBall y s)
      (_he : e ⟨x,mem_closedBall_self hs.le⟩=⟨y,mem_closedBall_self hs.le⟩),
      ∃ P : OpenPartialHomeomorph (OrbitSurface Γ) (OrbitSurface Δ),
        P.source=ball x s ∧ P.target=ball y s ∧
        (∀ z : ball x s,P z.val=(e ⟨z.val,(mem_ball.mp z.property).le⟩).val) ∧
        (∀ u∈P.source,∀ v∈P.source,
          quotientDistance Δ (P u) (P v)=quotientDistance Γ u v) ∧
        ∀ (lΓ : SL2Lift (Deck Γ)) (lΔ : SL2Lift (Deck Δ)),
          letI := nativeChartedSpace Γ lΓ
          letI := nativeChartedSpace Δ lΔ
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P P.source ∧
            ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P.symm P.target := by
  rcases hΓ with ⟨g1,g2,g3,g4,g5,g6,g7,g8⟩
  rcases hΔ with ⟨d1,d2,d3,d4,d5,d6,d7,d8⟩
  let hΓ : QuotientGeometrySpecification Γ := ⟨g1,g2,g3,g4,g5,g6,g7,g8⟩
  let hΔ : QuotientGeometrySpecification Δ := ⟨d1,d2,d3,d4,d5,d6,d7,d8⟩
  let := metricSpaceFromSpecification Γ hΓ
  let := metricSpaceFromSpecification Δ hΔ
  intro e he
  let eo := closedBall_iso_openBall x y s hs.le e he
  let : Nonempty (ball x s) := ⟨⟨x,mem_ball_self hs⟩⟩
  let : Nonempty (ball y s) := ⟨⟨y,mem_ball_self hs⟩⟩
  obtain ⟨P,hP,hP',hon⟩ := open_subset_isometry_partial (ball x s) (ball y s)
    isOpen_ball isOpen_ball eo
  have hdist : ∀ u∈P.source,∀ v∈P.source,
      quotientDistance Δ (P u) (P v)=quotientDistance Γ u v := by
    intro u hu v hv
    have hu' : u∈ball x s := hP ▸ hu
    have hv' : v∈ball x s := hP ▸ hv
    rw [←installed_dist_eq Δ hΔ,←installed_dist_eq Γ hΓ,
      hon ⟨u,hu'⟩,hon ⟨v,hv'⟩]
    exact eo.dist_eq ⟨u,hu'⟩ ⟨v,hv'⟩
  refine ⟨P,hP,hP',hon,hdist,?_⟩
  intro lΓ lΔ
  exact native_partial_isometry_smooth_both Γ Δ lΓ lΔ P hdist

end WP.V5.Brownian.BC.SmoothNativeBalls
