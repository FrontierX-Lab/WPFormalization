import Papers.WP.Proof.Analysis.Cohomology.ParametricIntervalSmooth

noncomputable section
namespace WP.Analysis.CompactPlanePrimitive
open MeasureTheory Set
open scoped ContDiff Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
 theorem anchored_primitive_contDiff (g : ℝ → E) (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    ContDiff ℝ ∞ (fun y => ∫ t in a..y,g t) := by
  exact contDiff_intervalIntegral_upper (fun p : ℝ × ℝ => g p.2)
    (hg.comp contDiff_snd) id contDiff_id a

 theorem anchored_primitive_hasDerivAt (g : ℝ → E) (hg : Continuous g) (a y : ℝ) :
    HasDerivAt (fun s => ∫ t in a..s,g t) (g y) y :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

omit [CompleteSpace E] in
 theorem horizontal_primitive_contDiff (h : ℝ × ℝ → E) (hh : ContDiff ℝ ∞ h) (a : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => ∫ t in a..p.1,h (t,p.2)) := by
  exact contDiff_intervalIntegral_upper (fun p : (ℝ × ℝ) × ℝ => h (p.2,p.1.2))
    (hh.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))
    Prod.fst contDiff_fst a

 theorem horizontal_primitive_fderiv (h : ℝ × ℝ → E) (hh : ContDiff ℝ ∞ h)
    (a : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ => ∫ t in a..z.1,h (t,z.2)) p (1,0)=h p := by
  let Q : ℝ × ℝ → E := fun z => ∫ t in a..z.1,h (t,z.2)
  have hQ := horizontal_primitive_contDiff h hh a
  have hc := ((hQ.differentiable (by simp) p).hasFDerivAt.comp p.1
    (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt
  have hd := anchored_primitive_hasDerivAt (fun t => h (t,p.2))
    (hh.continuous.comp (by fun_prop)) a p.1
  exact hc.unique hd

end WP.Analysis.CompactPlanePrimitive
