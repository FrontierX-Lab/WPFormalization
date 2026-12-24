import Papers.WP.Proof.Geometry.HyperplaneChartDifferentiability

noncomputable section
namespace WP.Geometry.FubiniStudy
open WP.Geometry.ProjectiveNodal WP.Geometry.ProjectiveLineBundle
open Set Topology Bundle IsManifold Filter
open scoped Manifold ContDiff

lemma mvfderiv_complex_comp {f : PLine → ℂ} {g : ℂ → ℂ} {p : PLine}
    (hf : MDifferentiableAt projectiveRealModel 𝓘(ℝ,ℂ) f p)
    (hg : DifferentiableAt ℝ g (f p)) :
    mvfderiv projectiveRealModel (g ∘ f) p=
      (fderiv ℝ g (f p)).comp (mvfderiv projectiveRealModel f p) := by
  convert mvfderiv_comp p hg.mdifferentiableAt hf using 1
  rw [mvfderiv_eq_fderiv]
  rfl

lemma chart_function_differentiable (i : Bool) (f : PLine → ℂ) (p : PLine)
    (hp : p∈(lineChart i).source)
    (hf : MDifferentiableAt projectiveRealModel 𝓘(ℝ,ℂ) f p) :
    DifferentiableAt ℝ (f ∘ pointPatch i) (lineChart i p) := by
  have he : pointPatch i (lineChart i p)=p := (lineChart i).left_inv hp
  have hff : MDifferentiableAt projectiveRealModel 𝓘(ℝ,ℂ) f
      (pointPatch i (lineChart i p)) := he.symm ▸ hf
  exact (hff.comp _ ((pointPatch_real_smooth i _).mdifferentiableAt (by simp))).differentiableAt

/-- Intrinsic derivative in any valid true projective chart. -/
lemma mvfderiv_eq_chart (i : Bool) (f : PLine → ℂ) (p : PLine)
    (hp : p∈(lineChart i).source)
    (hf : MDifferentiableAt projectiveRealModel 𝓘(ℝ,ℂ) f p) :
    mvfderiv projectiveRealModel f p=
      (fderiv ℝ (f ∘ pointPatch i) (lineChart i p)).comp
        (mvfderiv projectiveRealModel (lineChart i) p) := by
  rw [←mvfderiv_complex_comp (lineChart_real_differentiable i p hp)
    (chart_function_differentiable i f p hp hf)]
  apply mvfderiv_eq_of_eventuallyEq
  filter_upwards [(lineChart i).open_source.mem_nhds hp] with q hq
  exact congrArg f ((lineChart i).left_inv hq).symm

end WP.Geometry.FubiniStudy
