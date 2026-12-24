import Papers.WP.Proof.Spectral.CriticalMatching.SupportBudget.BasedDisplacement
import Papers.WP.Proof.Geometry.HyperbolicMetric
import Papers.WP.Proof.Local.CoreCover.CoreHull

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.SupportBudget
open Set Metric
open WP.Geometry.HyperbolicModel WP.V5.Local
open WP.V5.Spectral.FunnelPingPongProof
open scoped UpperHalfPlane MatrixGroups

/-- Joint continuity of the ACTUAL H² map follows from its genuine complex
coordinate lift and the existing embedding. No new family continuity field
is required downstream. -/
theorem joint_half_plane_map_continuous
    (φ : ℝ → ℍ → ℍ) (Φ : ℝ × ℂ → ℂ)
    (hΦ : ∀ (s : ℝ) (z : ℍ),Φ (s,(z:ℂ))=(φ s z:ℂ))
    {S : Set (ℝ × ℍ)} {Ω : Set (ℝ × ℂ)} (hc : ContinuousOn Φ Ω)
    (hS : ∀ p∈S,(p.1,(p.2:ℂ))∈Ω) :
    ContinuousOn (fun p : ℝ × ℍ => φ p.1 p.2) S := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have hh := hc.comp_continuous
    (show Continuous (fun p : S => (p.val.1,(p.val.2:ℂ))) by fun_prop)
    (fun p => hS p.val p.property)
  convert hh using 1
  funext p
  exact (hΦ p.val.1 p.val.2).symm

/-- A genuine moving point in the SAME actual core anchors a compact moving
carrier. The actual projected distance-to-core and the actual upstairs
distance to I are bounded by ONE positive constant, derived by compactness.
There is no assumed funnel-radius bound and no claim that I lies on an axis. -/
theorem compact_moving_core_anchor_bound
    {J : Set ℝ} (hJ : IsCompact J) (w : ℝ → ℝ)
    [∀ s : J,DiscreteTopology (sourceHom (w s.val)).range]
    [∀ s : J,IsCancelSMul (sourceHom (w s.val)).range ℍ]
    (K : Set ℍ) (hK : IsCompact K) (z₀ : ℍ) (φ : ℝ → ℍ → ℍ)
    (hφ : ContinuousOn (fun p : ℝ × ℍ => φ p.1 p.2) (J ×ˢ (K ∪ {z₀})))
    (hcore : ∀ s : J,φ s.val z₀∈CoreCover.coreDomain (sourcePSLHom (w s.val)).range) :
    ∃ R : ℝ,0<R ∧ ∀ s : J,∀ z∈K,
      dist (φ s.val z) UpperHalfPlane.I≤R ∧
      infDist (OrbitSurface.projection (sourceHom (w s.val)).range (φ s.val z))
        (OrbitSurface.projection (sourceHom (w s.val)).range ''
          CoreCover.coreDomain (sourcePSLHom (w s.val)).range)≤R := by
  have hfirst : ContinuousOn (fun p : ℝ × ℍ => φ p.1 p.2) (J ×ˢ K) :=
    hφ.mono (prod_mono Subset.rfl subset_union_left)
  have hanchor : ContinuousOn (fun p : ℝ × ℍ => φ p.1 z₀) (J ×ˢ K) :=
    hφ.comp (continuous_fst.prodMk continuous_const).continuousOn
      (fun p hp => ⟨hp.1,Or.inr rfl⟩)
  have hdI : ContinuousOn (fun p : ℝ × ℍ => dist (φ p.1 p.2) UpperHalfPlane.I) (J ×ˢ K) :=
    continuous_dist.comp_continuousOn (hfirst.prodMk continuousOn_const)
  have hdA : ContinuousOn (fun p : ℝ × ℍ => dist (φ p.1 p.2) (φ p.1 z₀)) (J ×ˢ K) :=
    continuous_dist.comp_continuousOn (hfirst.prodMk hanchor)
  have hsum : ContinuousOn (fun p : ℝ × ℍ => dist (φ p.1 p.2) UpperHalfPlane.I+
      dist (φ p.1 p.2) (φ p.1 z₀)) (J ×ˢ K) :=
    continuous_add.comp_continuousOn (hdI.prodMk hdA)
  obtain ⟨M,hM⟩ := (hJ.prod hK).bddAbove_image hsum
  refine ⟨max 1 M,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro s z hz
  have hh : dist (φ s.val z) UpperHalfPlane.I+dist (φ s.val z) (φ s.val z₀)≤M :=
    hM ⟨(s.val,z),⟨s.property,hz⟩,rfl⟩
  have hdistM : dist (φ s.val z) (φ s.val z₀)≤M := by
    have hnn : 0≤dist (φ s.val z) UpperHalfPlane.I := dist_nonneg
    linarith
  have hpointM : dist (φ s.val z) UpperHalfPlane.I≤M := by
    have hnn : 0≤dist (φ s.val z) (φ s.val z₀) := dist_nonneg
    linarith
  have hdist : dist (φ s.val z) (φ s.val z₀)≤ max 1 M := hdistM.trans (le_max_right _ _)
  refine ⟨hpointM.trans (le_max_right _ _),?_⟩
  have hanchor_mem : OrbitSurface.projection (sourceHom (w s.val)).range (φ s.val z₀)∈
      OrbitSurface.projection (sourceHom (w s.val)).range ''
        CoreCover.coreDomain (sourcePSLHom (w s.val)).range := ⟨φ s.val z₀,hcore s,rfl⟩
  exact (infDist_le_dist_of_mem hanchor_mem).trans
    ((OrbitSurface.dist_projection_le (sourceHom (w s.val)).range _ _).trans hdist)

end WP.V5.Stage1.SupportBudget
