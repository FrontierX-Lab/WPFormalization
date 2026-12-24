import Papers.WP.Proof.Probability.MonotoneProfile.OpenCylinders
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.Basic

noncomputable section
namespace WP.Probability.MonotoneProfile
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

/-- A finite set of actual endpoints controls every monotone competitor on a compact set.
The continuous comparison path need not itself be monotone. -/
theorem finite_endpoints_control (f : C(ℝ≥0, ℝ)) (K : Set ℝ≥0) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset ℝ≥0, ∀ g : C(ℝ≥0, ℝ), Monotone g →
      (∀ t ∈ F, |g t - f t| < ε / 4) → ∀ t ∈ K, |g t - f t| < ε := by
  classical
  have hnear (t : ℝ≥0) : f ⁻¹' Metric.ball (f t) (ε / 4) ∈ 𝓝 t :=
    (f.continuousAt t).preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
  choose l r hmem hnhds hsub using fun t =>
    exists_Icc_mem_subset_of_mem_nhds (hnear t)
  have hclose (t u : ℝ≥0) (hu : u ∈ Icc (l t) (r t)) : |f u - f t| < ε / 4 := by
    simpa only [mem_preimage, Metric.mem_ball, Real.dist_eq] using hsub t hu
  obtain ⟨T, _, hcover⟩ := hK.elim_nhds_subcover
    (fun t => Icc (l t) (r t)) (fun t _ => hnhds t)
  refine ⟨T.image l ∪ T.image r, ?_⟩
  intro g hg hpoints u hu
  obtain ⟨t, ht, hut⟩ := mem_iUnion₂.mp (hcover hu)
  have hgl := hpoints (l t) (Finset.mem_union.mpr
    (Or.inl (Finset.mem_image.mpr ⟨t, ht, rfl⟩)))
  have hgr := hpoints (r t) (Finset.mem_union.mpr
    (Or.inr (Finset.mem_image.mpr ⟨t, ht, rfl⟩)))
  have hlr : l t ≤ r t := (hmem t).1.trans (hmem t).2
  have hfl := hclose t (l t) ⟨le_rfl, hlr⟩
  have hfr := hclose t (r t) ⟨hlr, le_rfl⟩
  have hfu := hclose t u hut
  have hlow := hg hut.1
  have hupp := hg hut.2
  rw [abs_lt] at hgl hgr hfl hfr hfu ⊢
  constructor <;> linarith

/-- Finite endpoint evaluation is a local neighborhood criterion when competitors are monotone. -/
theorem finite_endpoints_neighborhood (f : C(ℝ≥0, ℝ))
    (G : Set C(ℝ≥0, ℝ)) (hG : IsOpen G) (hf : f ∈ G) :
    ∃ (F : Finset ℝ≥0) (δ : ℝ), 0 < δ ∧
      ∀ g : C(ℝ≥0, ℝ), Monotone g →
        (∀ t ∈ F, |g t - f t| < δ) → g ∈ G := by
  obtain ⟨⟨K, ε⟩, ⟨hK, hε⟩, hsub⟩ :=
    (nhds_basis_uniformity
      (Metric.uniformity_basis_dist.compactConvergenceUniformity (α := ℝ≥0))
      (x := f)).mem_iff.mp (hG.mem_nhds hf)
  obtain ⟨F, hF⟩ := finite_endpoints_control f K hK ε hε
  refine ⟨F, ε / 4, by positivity, ?_⟩
  intro g hg hp
  apply hsub
  change ∀ t ∈ K, dist (g t) (f t) < ε
  simpa only [Real.dist_eq] using hF g hg hp

/-- The local cylinders required by the supported finite-coordinate criterion. -/
theorem local_monotone_open_cylinder (G : Set C(ℝ≥0, ℝ))
    (hG : IsOpen G) (f : C(ℝ≥0, ℝ)) (hf : f ∈ G) :
    ∃ C : Set C(ℝ≥0, ℝ), IsOpenCylinder (fun f t => f t) C ∧
      f ∈ C ∧ C ∩ {g | Monotone g} ⊆ G := by
  classical
  obtain ⟨F, δ, hδ, hcontrol⟩ := finite_endpoints_neighborhood f G hG hf
  let e : Fin F.card ≃ F := (Finset.equivFin F).symm
  let t : Fin F.card → ℝ≥0 := fun i => (e i).val
  let A : Set (Fin F.card → ℝ) := {z | ∀ i, |z i - f (t i)| < δ}
  have hA : IsOpen A := by
    simpa only [A, Set.ofPred_forall, Pi.sub_apply] using
      isOpen_iInter_of_finite (fun i : Fin F.card =>
        isOpen_lt ((continuous_apply i).sub (continuous_const (y := f (t i)))).abs
          (continuous_const (y := δ)))
  refine ⟨(fun g i => g (t i)) ⁻¹' A, ⟨F.card, t, A, hA, rfl⟩, ?_, ?_⟩
  · change ∀ i, |f (t i) - f (t i)| < δ
    simpa only [sub_self, abs_zero] using fun _ : Fin F.card => hδ
  · intro g hg
    apply hcontrol g hg.2
    intro u hu
    have hi := hg.1 (e.symm ⟨u, hu⟩)
    simpa only [t, Equiv.apply_symm_apply] using hi

end WP.Probability.MonotoneProfile
