import Papers.WP.Proof.Analysis.Painleve.LineSectionAgreement
import Mathlib.Analysis.Normed.Affine.AddTorsor

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set

/-- Two equal-radius disks centered on an actual line have a common point of
that same line whenever they overlap. The explicit point is their midpoint. -/
theorem line_midpoint_mem_both_disks {z₀ d z : ℂ} {c₁ c₂ R : ℝ}
    (h₁ : z∈Metric.ball (z₀+(c₁ : ℂ)*d) R)
    (h₂ : z∈Metric.ball (z₀+(c₂ : ℂ)*d) R) :
    z₀+(((c₁+c₂)/2 : ℝ) : ℂ)*d∈Metric.ball (z₀+(c₁ : ℂ)*d) R ∧
    z₀+(((c₁+c₂)/2 : ℝ) : ℂ)*d∈Metric.ball (z₀+(c₂ : ℂ)*d) R := by
  have hm : midpoint ℝ (z₀+(c₁ : ℂ)*d) (z₀+(c₂ : ℂ)*d)=
      z₀+(((c₁+c₂)/2 : ℝ) : ℂ)*d := by
    simp only [midpoint_eq_smul_add,Complex.real_smul,Complex.ofReal_add,
      Complex.ofReal_div,Complex.ofReal_ofNat,invOf_eq_inv,Complex.ofReal_inv]
    ring
  have hd : dist (z₀+(c₁ : ℂ)*d) (z₀+(c₂ : ℂ)*d)<2*R := by
    have h := dist_triangle (z₀+(c₁ : ℂ)*d) z (z₀+(c₂ : ℂ)*d)
    rw [dist_comm (z₀+(c₁ : ℂ)*d) z] at h
    simp only [Metric.mem_ball] at h₁ h₂
    linarith
  constructor
  · rw [Metric.mem_ball,←hm,dist_midpoint_left]
    norm_num at hd ⊢
    linarith
  · rw [Metric.mem_ball,←hm,dist_midpoint_right]
    norm_num at hd ⊢
    linarith

/-- Actual sections anchored to a single existing line lift agree on every
complex overlap of their equal-radius disks, including any pole germs. No
compatibility assumption is added to the disk family. -/
theorem equal_radius_sections_agree {z₀ d : ℂ} {a b c₁ c₂ R : ℝ}
    (F : C(Metric.ball (z₀+(c₁ : ℂ)*d) R,SolutionGerm))
    (G : C(Metric.ball (z₀+(c₂ : ℂ)*d) R,SolutionGerm))
    (hF : ∀ z, (F z).point=(z : ℂ)) (hG : ∀ z, (G z).point=(z : ℂ))
    {Γ : ℝ → SolutionGerm} (hΓ : ContinuousOn Γ (Icc a b))
    (hbase : ∀ t∈Icc a b, (Γ t).point=z₀+(t : ℂ)*d)
    (hc₁ : c₁∈Icc a b) (hc₂ : c₂∈Icc a b) (hR : 0<R)
    (he₁ : Γ c₁=F ⟨z₀+(c₁ : ℂ)*d,Metric.mem_ball_self hR⟩)
    (he₂ : Γ c₂=G ⟨z₀+(c₂ : ℂ)*d,Metric.mem_ball_self hR⟩) :
    ∀ z : ↥(Metric.ball (z₀+(c₁ : ℂ)*d) R ∩ Metric.ball (z₀+(c₂ : ℂ)*d) R),
      F ⟨z,z.2.1⟩=G ⟨z,z.2.2⟩ := by
  intro z
  have hm := line_midpoint_mem_both_disks z.2.1 z.2.2
  have ht : (c₁+c₂)/2∈Icc a b := by constructor <;> linarith [hc₁.1,hc₁.2,hc₂.1,hc₂.2]
  exact sections_agree_of_common_line_lift F G (convex_ball _ _) (convex_ball _ _)
    hF hG hΓ hbase hc₁ hc₂ (Metric.mem_ball_self hR) (Metric.mem_ball_self hR)
    he₁ he₂ ht hm.1 hm.2 z

end WP.Analysis.PainleveGerms.SolutionGerm
