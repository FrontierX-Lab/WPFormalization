import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedPrimitiveStability
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalFamily

/-! The original quotient projections are injective on each fixed compact
chart in a neighborhood of a physical waist, including zero. -/

noncomputable section
set_option autoImplicit false

open Set Filter Metric Topology MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Stage1.MarkedPantsFamilyProposal
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelWaistBorel
open WP.Geometry.HyperbolicModel

/-- A fixed physical ball supplies an injective measurable chart with the
literal quotient area at every sufficiently nearby parameter. The proof
controls all true deck transformations through their common marked words. -/
theorem exists_uniform_literal_cutoff_chart (s₀ : ℝ≥0) (z₀ : ℍ) :
    ∃ r > 0, ∀ᶠ s : ℝ≥0 in 𝓝 s₀,
      let := literalNormalSourceFamily.discrete s
      let := literalNormalSourceFamily.free s
      InjOn (OrbitSurface.projection (sourceGroup s)) (closedBall z₀ r) ∧
        MeasurePreserving (OrbitSurface.projection (sourceGroup s))
          (volume.restrict (closedBall z₀ r))
          ((OrbitSurface.area (sourceGroup s)).restrict
            (OrbitSurface.projection (sourceGroup s) '' closedBall z₀ r)) := by
  let K := closedBall z₀ 1
  let W : Set (FreeGroup Bool) := {g | ∃ w ≥ 2, ∃ z ∈ K, sourceHom w g • z ∈ K}
  let T := W \ {1}
  have hW : W.Finite := normalized_pair_finite_compact_movers_at_endpoint K
    (isCompact_closedBall _ _)
  have hT : T.Finite := hW.sdiff
  let D (g : FreeGroup Bool) (s : ℝ≥0) := dist (wordMatrix (s : ℝ) g • z₀) z₀
  have hDPos (g : FreeGroup Bool) (hg : g ∈ T) : 0 < D g s₀ := by
    let : IsCancelSMul (sourceGroup s₀) ℍ := literalNormalSourceFamily.free s₀
    apply dist_pos.mpr
    intro h
    have hFix : originalWordEquiv s₀ g • z₀ = z₀ := h
    have hOne := IsCancelSMul.eq_one_of_smul hFix
    exact hg.2 (Set.mem_singleton_iff.mpr
      ((originalWordEquiv s₀).injective (hOne.trans ((originalWordEquiv s₀).map_one).symm)))
  have hC (g : FreeGroup Bool) : Continuous (D g) :=
    (((wordMatrix_continuous g).comp continuous_subtype_val).smul continuous_const).dist
      continuous_const
  let U := insert (1 : ℝ) ((fun g => D g s₀) '' T)
  have hU : U.Finite := (hT.image _).insert 1
  have hUpos (x : ℝ) (hx : x ∈ U) : 0 < x := by
    rcases Set.mem_insert_iff.mp hx with hx | ⟨g,hg,rfl⟩
    · exact hx.symm ▸ zero_lt_one
    · exact hDPos g hg
  obtain ⟨d,hd⟩ := hU.isCompact.exists_isLeast ⟨1,mem_insert _ _⟩
  have hdPos := hUpos d hd.1
  have hevent : ∀ᶠ s in 𝓝 s₀, ∀ g ∈ T, d / 2 < D g s := by
    apply hT.eventually_all.mpr
    intro g hg
    have hD : d ≤ D g s₀ := hd.2 (Or.inr (mem_image_of_mem _ hg))
    exact (isOpen_lt continuous_const (hC g)).mem_nhds (by
      change d / 2 < D g s₀
      linarith only [hdPos,hD])
  let r := min 1 (d / 8)
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  refine ⟨r,hr,?_⟩
  filter_upwards [hevent] with s hs
  let : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
  let : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s
  have hSmall : closedBall z₀ r ⊆ K := closedBall_subset_closedBall (min_le_left _ _)
  have hInj : InjOn (OrbitSurface.projection (sourceGroup s)) (closedBall z₀ r) := by
    intro z hz q hq hEq
    obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff (sourceGroup s) z q).mp hEq
    obtain ⟨g,rfl⟩ := (originalWordEquiv s).surjective a
    by_cases hg : g = 1
    · simpa only [hg,map_one,one_smul] using ha
    have hgZ : sourceHom (sourceParameter s) g • z = q := ha
    have hgW : g ∈ W := ⟨sourceParameter s,sourceParameter_le s,z,hSmall hz,by
      rw [hgZ]
      exact hSmall hq⟩
    have hgT : g ∈ T := ⟨hgW,hg⟩
    have hD : D g s ≤ r + r := by
      change dist (wordMatrix (s : ℝ) g • z₀) z₀ ≤ r + r
      have hDist := dist_triangle (wordMatrix (s : ℝ) g • z₀)
        (wordMatrix (s : ℝ) g • z) z₀
      change wordMatrix (s : ℝ) g • z = q at ha
      rw [(isometry_smul ℍ (wordMatrix (s : ℝ) g)).dist_eq,ha,dist_comm z₀ z] at hDist
      exact hDist.trans (add_le_add hz hq)
    exact (by linarith only [hs g hgT,hD,min_le_right 1 (d / 8),hdPos] : False).elim
  exact ⟨hInj,OrbitSurface.measurePreserving_projection_area_restrict (sourceGroup s)
    measurableSet_closedBall hInj⟩

end WP.V5.Spectral.SchulzeExact
