import Papers.WP.Proof.Analysis.Painleve.GlobalCauchyUniqueness

noncomputable section
namespace WP.Analysis.PainleveGlobal
open Set Filter PainleveGerms PainleveGerms.SolutionGerm
open scoped Topology

/-- The global continuation agrees with an actual representative over its
whole connected canonical meromorphic domain, not just near the base point. -/
theorem solution_eqOn_of_initial_representative (g : SolutionGerm) (f : ℂ → ℂ)
    {U : Set ℂ} (hf : MeromorphicNFOn f U) (hU : IsPreconnected U) (hp : g.point∈U)
    (hv : Valid f g.point) (hinit : ofFunction f g.point hv=g) : EqOn (solution g) f U := by
  have he : solution g =ᶠ[𝓝 g.point] f :=
    (ofFunction_eq_iff (solution_valid g g.point) hv).mp
      ((solution_initial_germ g).trans hinit.symm)
  exact MeromorphicContinuation.eqOn_of_germ (fun p _ => (solution_valid g p).1) hf hU hp he

/-- Every actual canonical meromorphic PI solution on a nonempty connected
open domain has a unique actual global canonical meromorphic extension.
This supplies genuine interior continuation of a constructed local/sectorial
solution; it does not assert pole-free behavior in any new sector. -/
theorem existsUnique_global_extension {f : ℂ → ℂ} {U : Set ℂ} {p : ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hp : p∈U) (hf : MeromorphicNFOn f U)
    (hode : ∀ z∈U, AnalyticAt ℂ f z → deriv (deriv f) z=6*f z^2-6*z) :
    ∃! F : ℂ → ℂ, MeromorphicNFOn F Set.univ ∧
      (∀ z, AnalyticAt ℂ F z → deriv (deriv F) z=6*F z^2-6*z) ∧ EqOn F f U := by
  have hv : Valid f p := valid_of_meromorphic_pi hU hf hode hp
  let g := ofFunction f p hv
  have hext : EqOn (solution g) f U :=
    solution_eqOn_of_initial_representative g f hf hconn hp hv rfl
  refine ⟨solution g,⟨solution_meromorphicNFOn g,solution_ode g,hext⟩,?_⟩
  rintro F ⟨hF,_hFode,hFeq⟩
  have hnear : F =ᶠ[𝓝 p] solution g := by
    filter_upwards [hU.mem_nhds hp] with z hz
    exact (hFeq hz).trans (hext hz).symm
  funext z
  exact MeromorphicContinuation.eqOn_of_germ hF (solution_meromorphicNFOn g)
    isPreconnected_univ (mem_univ p) hnear (mem_univ z)

end WP.Analysis.PainleveGlobal
