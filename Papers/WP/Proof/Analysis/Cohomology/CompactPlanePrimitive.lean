import Papers.WP.Proof.Analysis.Cohomology.CompactMarginal
import Papers.WP.Proof.Analysis.Cohomology.SmoothPrimitives

noncomputable section
namespace WP.Analysis.CompactPlanePrimitive
open MeasureTheory Set Metric
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Every smooth compactly supported top-form coefficient of integral zero on
the real plane has a genuinely smooth compactly supported primitive. The two
partial derivatives below are the actual real Frechet derivatives. -/
theorem exists_compact_primitive (q : ℝ × ℝ → E) (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) (hz : (∫ p, q p)=0) :
    ∃ P Q : ℝ × ℝ → E,
      ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ Q ∧ HasCompactSupport P ∧ HasCompactSupport Q ∧
      ∀ p, fderiv ℝ Q p (1,0)-fderiv ℝ P p (0,1)=q p := by
  obtain ⟨R,hR,hqvan⟩ := exists_rectangular_bound q hc
  have hR0 : 0 ≤ R := by linarith
  let g := marginal q
  have hg : ContDiff ℝ ∞ g := marginal_contDiff q hq hqvan
  have hgvan : ∀ y, R ≤ |y| → g y=0 := fun y hy => marginal_zero_on_tails q hqvan hy
  have hgzero : (∫ y, g y)=0 := (marginal_integral q hq.continuous hc).trans hz
  let h : ℝ × ℝ → E := fun p => q p-unitBump p.1 • g p.2
  have hh : ContDiff ℝ ∞ h := hq.sub
    ((unitBump_contDiff.comp contDiff_fst).smul (hg.comp contDiff_snd))
  have hhvan : ∀ p, R ≤ |p.1| ∨ R ≤ |p.2| → h p=0 := by
    intro p hp
    change q p-unitBump p.1 • g p.2=0
    rw [hqvan p hp]
    rcases hp with hx|hy
    · rw [unitBump_zero_of_two_le_abs (hR.le.trans hx),zero_smul,sub_zero]
    · rw [hgvan p.2 hy,smul_zero,sub_zero]
  have hqint (y : ℝ) : Integrable (fun t => q (t,y)) := by
    apply (hq.continuous.comp (by fun_prop) : Continuous (fun t => q (t,y))).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-R) R))
    intro t ht
    apply hqvan (t,y) (Or.inl ?_)
    by_contra hh
    have ha := abs_lt.mp (lt_of_not_ge hh)
    exact ht ⟨ha.1.le,ha.2.le⟩
  have hint (y : ℝ) : Integrable (fun t => unitBump t • g y) :=
    (unitBump_contDiff.continuous.integrable_of_hasCompactSupport unitBump_hasCompactSupport).smul_const (g y)
  have hhzero (y : ℝ) : (∫ t, h (t,y))=0 := by
    change (∫ t, q (t,y)-unitBump t • g y)=0
    rw [integral_sub (hqint y) (hint y),integral_smul_const,unitBump_integral,one_smul]
    exact sub_self (g y)
  let B : ℝ → E := fun y => ∫ t in -R..y,g t
  let P : ℝ × ℝ → E := fun p => -(unitBump p.1 • B p.2)
  let Q : ℝ × ℝ → E := fun p => ∫ t in -R..p.1,h (t,p.2)
  have hB : ContDiff ℝ ∞ B := anchored_primitive_contDiff g hg (-R)
  have hP : ContDiff ℝ ∞ P := ((unitBump_contDiff.comp contDiff_fst).smul
    (hB.comp contDiff_snd)).neg
  have hQ : ContDiff ℝ ∞ Q := horizontal_primitive_contDiff h hh (-R)
  have hPc : HasCompactSupport P := by
    apply HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-R) R ×ˢ Icc (-R) R))
    intro p hp
    by_cases hx : R ≤ |p.1|
    · simp [P,unitBump_zero_of_two_le_abs (hR.le.trans hx)]
    · have hy : R ≤ |p.2| := by
        by_contra hy
        exact hp ⟨⟨(abs_lt.mp (lt_of_not_ge hx)).1.le,(abs_lt.mp (lt_of_not_ge hx)).2.le⟩,
          ⟨(abs_lt.mp (lt_of_not_ge hy)).1.le,(abs_lt.mp (lt_of_not_ge hy)).2.le⟩⟩
      have hb : B p.2=0 := anchored_integral_zero_on_tails hR0 hgvan hgzero hy
      simp [P,hb]
  have hQc : HasCompactSupport Q := hasCompactSupport_horizontal_primitive hR0 hhvan hhzero
  refine ⟨P,Q,hP,hQ,hPc,hQc,?_⟩
  intro p
  have hQx : fderiv ℝ Q p (1,0)=h p := horizontal_primitive_fderiv h hh (-R) p
  have hPy : fderiv ℝ P p (0,1)=-(unitBump p.1 • g p.2) := by
    have hBder := anchored_primitive_hasDerivAt g hg.continuous (-R) p.2
    have hslice := (hBder.const_smul (unitBump p.1)).neg
    have hcomp := ((hP.differentiable (by simp) p).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt
    exact hcomp.unique hslice
  rw [hQx,hPy]
  change q p-unitBump p.1 • g p.2-(-(unitBump p.1 • g p.2))=q p
  abel

end WP.Analysis.CompactPlanePrimitive
