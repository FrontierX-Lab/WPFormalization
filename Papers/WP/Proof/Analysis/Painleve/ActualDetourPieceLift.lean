import Papers.WP.Proof.Analysis.Painleve.LineDiskAssignment
import Papers.WP.Proof.Analysis.Painleve.PhysicalDetourPieces

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set HuYanDetour

/-- Every actual geometric piece has a constructed actual regular germ lift.
Regularity on the remaining line comes from the current line invariant; on
arcs it comes from the actual returning disk. Compatibility of all disks and
of their old line values is proved by `lineDiskAssignment`, not assumed. -/
theorem actual_detour_piece_lift {n : ℕ} {c : Fin n → ℝ} {r R L A : ℝ} {z₀ d : ℂ}
    (hr : 0<r) (hrR : r<R) (hd : ‖d‖=1)
    (F : ∀ i, C(Metric.ball (z₀+(c i : ℂ)*d) R,SolutionGerm))
    (hF : ∀ i z, (F i z).point=(z : ℂ))
    {Γ : ℝ → SolutionGerm} (hΓ : ContinuousOn Γ (Icc 0 L))
    (hbase : ∀ t∈Icc 0 L, (Γ t).point=z₀+(t : ℂ)*d)
    (hc : ∀ i, c i∈Icc 0 L)
    (hanchor : ∀ i, Γ (c i)=F i ⟨z₀+(c i : ℂ)*d,Metric.mem_ball_self (hr.trans hrR)⟩)
    (hcircle : ∀ i (z : Metric.ball (z₀+(c i : ℂ)*d) R),
      dist (z : ℂ) (z₀+(c i : ℂ)*d)=r → Regular (F i z) ∧ ‖value (F i z)‖≤A)
    (hgood : ∀ t∈Icc 0 L, (∀ i, r≤dist (z₀+(t : ℂ)*d) (z₀+(c i : ℂ)*d)) →
      Regular (Γ t) ∧ ‖value (Γ t)‖≤A)
    (p : Piece) (hloc : FiniteLocatedPiece c r L p)
    (havoid : ∀ t∈Icc (0 : ℝ) 1, ∀ i, r≤‖p.eval t-(c i : ℂ)‖) :
    ContinuousOn (fun t => lineDiskAssignment c R z₀ d F Γ (physicalPiece z₀ d p t)) (Icc 0 1) ∧
    ∀ t∈Icc (0 : ℝ) 1,
      Regular (lineDiskAssignment c R z₀ d F Γ (physicalPiece z₀ d p t)) ∧
      ‖value (lineDiskAssignment c R z₀ d F Γ (physicalPiece z₀ d p t))‖≤A ∧
      (lineDiskAssignment c R z₀ d F Γ (physicalPiece z₀ d p t)).point=physicalPiece z₀ d p t := by
  have hR := hr.trans hrR
  have hd0 : d≠0 := by intro he; simp only [he,norm_zero] at hd; norm_num at hd
  rcases hloc with ⟨a,ha,b,hb,rfl⟩|⟨i,a,b,rfl⟩
  · have hparam : ∀ t∈Icc (0 : ℝ) 1, a+t*(b-a)∈Icc (0 : ℝ) L :=
      fun _ ht => real_line_parameter_in_Icc ha hb ht
    have heq : ∀ t∈Icc (0 : ℝ) 1,
        lineDiskAssignment c R z₀ d F Γ (physicalPiece z₀ d (Piece.line a b) t)=Γ (a+t*(b-a)) := by
      intro t ht
      rw [physicalPiece_real_line]
      exact lineDiskAssignment_eq_line F hF hΓ hbase hc hR hd0 hanchor (hparam t ht)
    constructor
    · exact (hΓ.comp (show ContinuousOn (fun t : ℝ => a+t*(b-a)) (Icc 0 1) by fun_prop)
        hparam).congr heq
    · intro t ht
      rw [heq t ht]
      have h := hgood (a+t*(b-a)) (hparam t ht) (by
        intro j
        rw [←physicalPiece_real_line z₀ d a b t,physicalPiece_dist_center z₀ hd]
        exact havoid t ht j)
      exact ⟨h.1,h.2,by rw [hbase _ (hparam t ht),physicalPiece_real_line]⟩
  · have hdist : ∀ t, dist (physicalPiece z₀ d (Piece.arc (c i) r a b) t)
        (z₀+(c i : ℂ)*d)=r := by
      intro t
      rw [physicalPiece_dist_center z₀ hd]
      simpa only [Metric.mem_sphere,dist_eq_norm] using arc_mem_sphere (c i) hr.le a b t
    have hmap : MapsTo (physicalPiece z₀ d (Piece.arc (c i) r a b)) (Icc (0 : ℝ) 1)
        (Metric.ball (z₀+(c i : ℂ)*d) R) := by
      intro t _
      rw [Metric.mem_ball,hdist]
      exact hrR
    constructor
    · exact (lineDiskAssignment_continuousOn_disk F hF hΓ hbase hc hR hanchor i).comp
        (physicalPiece_continuous _ _ _).continuousOn hmap
    · intro t ht
      rw [lineDiskAssignment_eq_section F hF hΓ hbase hc hR hanchor i (hmap ht)]
      exact ⟨(hcircle i _ (hdist t)).1,(hcircle i _ (hdist t)).2,hF i _⟩

end WP.Analysis.PainleveGerms.SolutionGerm
