import Papers.WP.Proof.Analysis.Cohomology.CompactPrimitiveSupport

noncomputable section
namespace WP.Analysis.CompactPlanePrimitive
open MeasureTheory Set Metric
open scoped ContDiff Topology

/-- Every actual compact support admits a strict rectangular bound. -/
theorem exists_rectangular_bound {E : Type*} [Zero E] (q : ℝ × ℝ → E)
    (hq : HasCompactSupport q) :
    ∃ R : ℝ, 2 < R ∧ ∀ p, R ≤ |p.1| ∨ R ≤ |p.2| → q p=0 := by
  obtain ⟨R,hR,hbound⟩ := hq.isBounded.exists_pos_norm_lt
  refine ⟨R+3,by linarith,?_⟩
  intro p hp
  by_contra hne
  have hnorm := hbound p (subset_tsupport q hne)
  rcases hp with hx|hy
  · have hh := norm_fst_le p
    rw [Real.norm_eq_abs] at hh
    linarith
  · have hh := norm_snd_le p
    rw [Real.norm_eq_abs] at hh
    linarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def marginal (q : ℝ × ℝ → E) (y : ℝ) : E := ∫ x : ℝ, q (x,y)

theorem marginal_eq_compact_integral (q : ℝ × ℝ → E) {R : ℝ}
    (hvan : ∀ p, R ≤ |p.1| ∨ R ≤ |p.2| → q p=0) (y : ℝ) :
    marginal q y = ∫ x in Icc (-R) R, q (x,y) := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  apply hvan (x,y) (Or.inl ?_)
  by_contra h
  have hh := abs_lt.mp (lt_of_not_ge h)
  exact hx ⟨hh.1.le,hh.2.le⟩

theorem marginal_contDiff (q : ℝ × ℝ → E) (hq : ContDiff ℝ ∞ q)
    {R : ℝ} (hvan : ∀ p, R ≤ |p.1| ∨ R ≤ |p.2| → q p=0) :
    ContDiff ℝ ∞ (marginal q) := by
  have he : marginal q = fun y => ∫ x in Icc (-R) R, q (x,y) :=
    funext (marginal_eq_compact_integral q hvan)
  rw [he]
  exact contDiff_infty_setIntegral_compact (fun p : ℝ × ℝ => q (p.2,p.1))
    (hq.comp (contDiff_snd.prodMk contDiff_fst)) isCompact_Icc

theorem marginal_zero_on_tails (q : ℝ × ℝ → E) {R : ℝ}
    (hvan : ∀ p, R ≤ |p.1| ∨ R ≤ |p.2| → q p=0) {y : ℝ} (hy : R ≤ |y|) :
    marginal q y=0 := by
  unfold marginal
  have he : (fun x => q (x,y)) = 0 := funext fun x => hvan (x,y) (Or.inr hy)
  rw [he]
  exact integral_zero _ _

theorem marginal_hasCompactSupport (q : ℝ × ℝ → E) {R : ℝ}
    (hvan : ∀ p, R ≤ |p.1| ∨ R ≤ |p.2| → q p=0) : HasCompactSupport (marginal q) := by
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-R) R))
  intro y hy
  apply marginal_zero_on_tails q hvan
  by_contra h
  have hh := abs_lt.mp (lt_of_not_ge h)
  exact hy ⟨hh.1.le,hh.2.le⟩

theorem marginal_integral (q : ℝ × ℝ → E) (hq : Continuous q) (hc : HasCompactSupport q) :
    (∫ y, marginal q y) = ∫ p, q p := by
  exact (integral_prod_symm q (hq.integrable_of_hasCompactSupport hc)).symm

/-- A concrete normalized real C∞ bump; this is not existential input data. -/
def unitBump : ℝ → ℝ :=
  (⟨1,2,by norm_num,by norm_num⟩ : ContDiffBump (0 : ℝ)).normed volume

theorem unitBump_contDiff : ContDiff ℝ ∞ unitBump := ContDiffBump.contDiff_normed _
theorem unitBump_hasCompactSupport : HasCompactSupport unitBump := ContDiffBump.hasCompactSupport_normed _
theorem unitBump_integral : (∫ x,unitBump x)=1 := ContDiffBump.integral_normed _

theorem unitBump_zero_of_two_le_abs {x : ℝ} (hx : 2 ≤ |x|) : unitBump x=0 := by
  rw [← Function.notMem_support]
  change x ∉ Function.support ((⟨1,2,by norm_num,by norm_num⟩ : ContDiffBump (0 : ℝ)).normed volume)
  rw [ContDiffBump.support_normed_eq]
  simpa [Metric.mem_ball,Real.dist_eq] using not_lt.mpr hx

end WP.Analysis.CompactPlanePrimitive
