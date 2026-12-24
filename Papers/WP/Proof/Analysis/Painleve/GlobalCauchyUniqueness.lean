import Papers.WP.Proof.Analysis.Painleve.GlobalMeromorphicSolution

noncomputable section
namespace WP.Analysis.PainleveGlobal
open Set Filter PainleveGerms PainleveGerms.SolutionGerm
open scoped Topology

/-- Canonical meromorphic normal form makes the global continuation literally
unique, including values assigned at poles, from its original full germ. -/
theorem solution_unique_of_initial_germ (g : SolutionGerm) (f : ℂ → ℂ)
    (hf : MeromorphicNFOn f Set.univ) (hv : Valid f g.point)
    (hinit : ofFunction f g.point hv=g) : f=solution g := by
  have he : f =ᶠ[𝓝 g.point] solution g :=
    (ofFunction_eq_iff hv (solution_valid g g.point)).mp
      (hinit.trans (solution_initial_germ g).symm)
  funext z
  exact MeromorphicContinuation.eqOn_of_germ hf (solution_meromorphicNFOn g)
    isPreconnected_univ (mem_univ g.point) he (mem_univ z)

/-- Any actual global canonical meromorphic solution of the original PI
normalization with the same complex Cauchy data is the constructed solution. -/
theorem cauchy_solution_unique (p a b : ℂ) (f : ℂ → ℂ)
    (hf : MeromorphicNFOn f Set.univ) (ha : AnalyticAt ℂ f p)
    (hvalue : f p=a) (hslope : deriv f p=b)
    (hode : ∀ z, AnalyticAt ℂ f z → deriv (deriv f) z=6*f z^2-6*z) :
    f=solution (finiteData p a b) := by
  have hv : Valid f p := ⟨hf (mem_univ p),Filter.Eventually.of_forall hode⟩
  have hg := finiteData_eq_ofFunction hv ha
  rw [hvalue,hslope] at hg
  exact solution_unique_of_initial_germ (finiteData p a b) f hf hv hg.symm

/-- Global meromorphic existence and uniqueness for every actual complex PI
Cauchy datum, with the original equation at every analytic point. -/
theorem existsUnique_global_cauchy_solution (p a b : ℂ) :
    ∃! f : ℂ → ℂ, MeromorphicNFOn f Set.univ ∧ AnalyticAt ℂ f p ∧
      f p=a ∧ deriv f p=b ∧
      ∀ z, AnalyticAt ℂ f z → deriv (deriv f) z=6*f z^2-6*z := by
  obtain ⟨f,hf,ha,hvalue,hslope,hode⟩ := exists_global_cauchy_solution p a b
  refine ⟨f,⟨hf,ha,hvalue,hslope,hode⟩,?_⟩
  rintro f' ⟨hf',ha',hvalue',hslope',hode'⟩
  exact (cauchy_solution_unique p a b f' hf' ha' hvalue' hslope' hode').trans
    (cauchy_solution_unique p a b f hf ha hvalue hslope hode).symm

end WP.Analysis.PainleveGlobal
