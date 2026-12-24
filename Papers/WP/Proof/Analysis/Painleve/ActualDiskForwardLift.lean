import Papers.WP.Proof.Analysis.Painleve.UnitLineGeometry
import Papers.WP.Proof.Analysis.Painleve.DiskSectionPaths

noncomputable section
namespace WP.Analysis.PainleveLineContinuation
open Set PainleveGerms PainleveGerms.SolutionGerm

/-- The actual forward line stays inside the genuine larger disk, including
its returning-circle endpoint. -/
theorem disk_forward_line_mapsTo {p d : ℂ} {r R : ℝ}
    (hd : ‖d‖=1) (hrR : r<R) :
    MapsTo (fun t : ℝ => p+(t : ℂ)*d) (Icc 0 r) (Metric.ball p R) := by
  intro t ht
  have he := unit_line_dist p hd t 0
  simp only [Complex.ofReal_zero,zero_mul,add_zero,sub_zero,abs_of_nonneg ht.1] at he
  rw [Metric.mem_ball,he]
  exact ht.2.trans_lt hrR

theorem actual_disk_forward_lift {p d : ℂ} {r R : ℝ} {D : ℂ → SolutionGerm}
    (hd : ‖d‖=1) (hrR : r<R)
    (hcont : ContinuousOn D (Metric.ball p R))
    (hpoint : ∀ z∈Metric.ball p R, (D z).point=z) :
    ContinuousOn (fun t : ℝ => D (p+(t : ℂ)*d)) (Icc 0 r) ∧
      ∀ t∈Icc 0 r, (D (p+(t : ℂ)*d)).point=p+(t : ℂ)*d := by
  have hmap := disk_forward_line_mapsTo (p := p) hd hrR
  exact ⟨hcont.comp (by fun_prop) hmap,fun _ ht => hpoint _ (hmap ht)⟩

theorem actual_disk_forward_endpoint {p d : ℂ} {r A : ℝ} {D : ℂ → SolutionGerm}
    (hd : ‖d‖=1) (hr : 0≤r)
    (hcircle : ∀ z, dist z p=r → Regular (D z) ∧ ‖value (D z)‖<A) :
    Regular (D (p+(r : ℂ)*d)) ∧ ‖value (D (p+(r : ℂ)*d))‖<A := by
  apply hcircle
  have he := unit_line_dist p hd r 0
  simpa only [Complex.ofReal_zero,zero_mul,add_zero,sub_zero,abs_of_nonneg hr] using he

end WP.Analysis.PainleveLineContinuation
