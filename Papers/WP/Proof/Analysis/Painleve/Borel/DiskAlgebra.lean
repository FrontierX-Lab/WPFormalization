import Papers.WP.Proof.Analysis.Painleve.Borel.ContinuousVolterraOperator
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The actual disk algebra, as a closed subspace of continuous functions on a complex closed disk.
The analytic condition refers to the existing actual zero extension `extendValue`, restricted to
the open disk. Its completeness is proved from locally uniform preservation of holomorphicity. -/

noncomputable section

namespace WP.Analysis.PainleveBorel

open Set Filter
open scoped Topology

/-- Norm convergence of continuous maps on a compact complex set gives uniform convergence
of their actual extensions on that set. -/
theorem diskAlgebra_extendValue_tendstoUniformlyOn {K : Set ℂ} [CompactSpace K]
    {ι : Type*} {l : Filter ι} {u : ι → C(K, ℂ)} {v : C(K, ℂ)}
    (h : Tendsto u l (𝓝 v)) :
    TendstoUniformlyOn (fun n => extendValue (u n)) (extendValue v) l K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp h) ε hε] with n hn z hz
  have hbound := (v - u n).norm_coe_le_norm ⟨z, hz⟩
  have he : ‖v - u n‖ = dist (u n) v := by rw [dist_eq_norm, norm_sub_rev]
  rw [he] at hbound
  rw [extendValue_coe v ⟨z, hz⟩, extendValue_coe (u n) ⟨z, hz⟩, dist_eq_norm]
  exact hbound.trans_lt hn

/-- The continuous functions on a closed disk that are analytic in its interior form a
closed set for the actual supremum norm. This holds for every real radius, including empty disks. -/
theorem isClosed_diskAlgebra (ρ : ℝ) :
    IsClosed {u : C(Metric.closedBall (0 : ℂ) ρ, ℂ) |
      AnalyticOnNhd ℂ (extendValue u) (Metric.ball (0 : ℂ) ρ)} := by
  refine IsSeqClosed.isClosed ?_
  intro u v hu hv
  have huni := (diskAlgebra_extendValue_tendstoUniformlyOn hv).mono
    Metric.ball_subset_closedBall
  exact (huni.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (hu n).differentiableOn)
    Metric.isOpen_ball).analyticOnNhd Metric.isOpen_ball

/-- Actual continuous complex-valued functions on the closed disk, analytic on the open disk.
The extension outside the closed disk is used only to express ordinary complex analyticity. -/
def DiskAlgebra (ρ : ℝ) :=
  {u : C(Metric.closedBall (0 : ℂ) ρ, ℂ) //
    AnalyticOnNhd ℂ (extendValue u) (Metric.ball (0 : ℂ) ρ)}

namespace DiskAlgebra

variable {ρ : ℝ}

instance : MetricSpace (DiskAlgebra ρ) :=
  inferInstanceAs (MetricSpace {u : C(Metric.closedBall (0 : ℂ) ρ, ℂ) //
    AnalyticOnNhd ℂ (extendValue u) (Metric.ball (0 : ℂ) ρ)})

/-- Completeness is inherited from the ambient continuous function space after proving closedness. -/
instance : CompleteSpace (DiskAlgebra ρ) :=
  (isClosed_diskAlgebra ρ).completeSpace_coe

instance : Zero (DiskAlgebra ρ) where
  zero := ⟨0, by
    have hz : extendValue (0 : C(Metric.closedBall (0 : ℂ) ρ, ℂ)) = (fun _ => 0) := by
      funext z
      classical
      simp [extendValue]
    rw [hz]
    exact analyticOnNhd_const⟩

instance : Inhabited (DiskAlgebra ρ) := ⟨0⟩

@[simp] theorem val_zero : (0 : DiskAlgebra ρ).val = 0 := rfl

/-- The metric on the disk algebra is exactly the ambient supremum metric. -/
theorem dist_eq (u v : DiskAlgebra ρ) : dist u v = dist u.val v.val := rfl

theorem isometry_val : Isometry (fun u : DiskAlgebra ρ => u.val) :=
  isometry_subtype_coe

theorem analyticOnNhd_extendValue (u : DiskAlgebra ρ) :
    AnalyticOnNhd ℂ (extendValue u.val) (Metric.ball (0 : ℂ) ρ) := u.property

theorem continuousOn_extendValue (u : DiskAlgebra ρ) :
    ContinuousOn (extendValue u.val) (Metric.closedBall (0 : ℂ) ρ) :=
  extendValue_continuousOn u.val

theorem norm_eval_le (u : DiskAlgebra ρ) (z : Metric.closedBall (0 : ℂ) ρ) :
    ‖u.val z‖ ≤ ‖u.val‖ := u.val.norm_coe_le_norm z

theorem dist_eval_le (u v : DiskAlgebra ρ) (z : Metric.closedBall (0 : ℂ) ρ) :
    dist (u.val z) (v.val z) ≤ dist u v := by
  rw [dist_eq, dist_eq_norm, dist_eq_norm]
  exact (u.val - v.val).norm_coe_le_norm z

end DiskAlgebra

end WP.Analysis.PainleveBorel
