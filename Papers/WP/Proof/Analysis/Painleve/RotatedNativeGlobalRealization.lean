import Papers.WP.Proof.Analysis.Painleve.RotatedNativeLocalInverse
import Papers.WP.Proof.Analysis.Painleve.GlobalMeromorphicSolution

noncomputable section
namespace WP.Analysis.PainleveRotatedNative
open Complex Filter Set PainleveGerms PainleveGerms.SolutionGerm
open scoped Topology

variable {b : ℂ}

theorem slit_input_ne_zero {x : ℂ} (hx : (Complex.exp b*x)/(action : ℂ)∈Complex.slitPlane) : x≠0 := by
  intro hzero
  apply Complex.slitPlane_ne_zero hx
  simp only [hzero,mul_zero,zero_div]

/-- The actual local inverse produces a PI germ, and the proved global PI
existence theorem realizes it by one actual globally meromorphic function. -/
theorem exists_global_pi_from_native_germ (h : ℂ → ℂ) (x₀ : ℂ)
    (hx : (Complex.exp b*x₀)/(action : ℂ)∈Complex.slitPlane) (hh : AnalyticAt ℂ h x₀)
    (hode : ∀ᶠ x in 𝓝 x₀, nativeResidual h x=0) :
    ∃ u : ℂ → ℂ, MeromorphicNFOn u Set.univ ∧
      (∀ z, AnalyticAt ℂ u z → deriv (deriv u) z=6*u z^2-6*z) ∧
      (nativeTransform b) u =ᶠ[𝓝 x₀] h := by
  obtain ⟨v,hva,hvode,hmatch⟩ := exists_local_pi_of_native h x₀ (slit_input_ne_zero hx) hx hh hode
  have hv : Valid v ((coordinate b) x₀) := by
    refine ⟨hva.meromorphicNFAt,?_⟩
    filter_upwards [hvode] with z hz
    intro _ha
    unfold piResidual at hz
    linear_combination hz
  let g := ofFunction v ((coordinate b) x₀) hv
  let u := PainleveGlobal.solution g
  have he : u =ᶠ[𝓝 ((coordinate b) x₀)] v :=
    (ofFunction_eq_iff (PainleveGlobal.solution_valid g ((coordinate b) x₀)) hv).mp
      (PainleveGlobal.solution_initial_germ g)
  exact ⟨u,PainleveGlobal.solution_meromorphicNFOn g,PainleveGlobal.solution_ode g,
    (nativeTransform_congr_germ hx he).trans hmatch⟩

/-- On a connected genuine native solution domain, the same global PI
function realizes the whole native function. Identity is applied to u∘(coordinate b)
and the analytic reconstructed function, whose canonical meromorphic germs
are controlled even when unrelated global poles exist elsewhere. -/
theorem exists_global_pi_realizing_native {h : ℂ → ℂ} {U : Set ℂ} {x₀ : ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hx₀ : x₀∈U)
    (hslit : ∀ x∈U, (Complex.exp b*x)/(action : ℂ)∈Complex.slitPlane)
    (hh : AnalyticOnNhd ℂ h U) (hode : ∀ x∈U, nativeResidual h x=0) :
    ∃ u : ℂ → ℂ, MeromorphicNFOn u Set.univ ∧
      (∀ z, AnalyticAt ℂ u z → deriv (deriv u) z=6*u z^2-6*z) ∧ EqOn ((nativeTransform b) u) h U := by
  have hevent : ∀ᶠ x in 𝓝 x₀, nativeResidual h x=0 := by
    filter_upwards [hU.mem_nhds hx₀] with x hx
    exact hode x hx
  obtain ⟨u,hu,hpi,hnear⟩ := exists_global_pi_from_native_germ h x₀ (hslit x₀ hx₀) (hh x₀ hx₀) hevent
  let v : ℂ → ℂ := fun x => (h x+1-4/(25*x^2))*(fifthRoot b) x^2
  have hcompNF : MeromorphicNFOn (fun x => u ((coordinate b) x)) U := by
    intro x hx
    exact (meromorphicNFAt_comp_iff_of_deriv_ne_zero (coordinate_analyticAt x (hslit x hx))
      (coordinate_deriv_ne_zero x (slit_input_ne_zero (hslit x hx)) (hslit x hx))).mpr (hu (mem_univ _))
  have hvNF : MeromorphicNFOn v U := by
    intro x hx
    apply AnalyticAt.meromorphicNFAt
    apply AnalyticAt.mul _ ((fifthRoot_analyticAt x (hslit x hx)).pow 2)
    apply AnalyticAt.sub ((hh x hx).add analyticAt_const)
    exact analyticAt_const.div (analyticAt_const.mul (analyticAt_id.pow 2))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (slit_input_ne_zero (hslit x hx))))
  have hnear' : (fun x => u ((coordinate b) x)) =ᶠ[𝓝 x₀] v := by
    filter_upwards [hnear] with x hx
    change u ((coordinate b) x)=(h x+1-4/(25*x^2))*(fifthRoot b) x^2
    rw [←nativeTransform_reconstruct u x,hx]
  have hall := MeromorphicContinuation.eqOn_of_germ hcompNF hvNF hconn hx₀ hnear'
  refine ⟨u,hu,hpi,?_⟩
  intro x hx
  dsimp only [nativeTransform]
  have heq : u ((coordinate b) x)=v x := hall hx
  rw [heq]
  dsimp only [v]
  field_simp [fifthRoot_ne_zero x]
  ring

/-- The extension is the actual transformed global PI function. Its equation
holds at every analytic point of the entire prescribed logarithm branch,
including points beyond the original Borel-Laplace exterior domain. -/
theorem exists_native_extension {h : ℂ → ℂ} {U : Set ℂ} {x₀ : ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hx₀ : x₀∈U)
    (hslit : ∀ x∈U, (Complex.exp b*x)/(action : ℂ)∈Complex.slitPlane)
    (hh : AnalyticOnNhd ℂ h U) (hode : ∀ x∈U, nativeResidual h x=0) :
    ∃ H : ℂ → ℂ, EqOn H h U ∧
      ∀ x, (Complex.exp b*x)/(action : ℂ)∈Complex.slitPlane → AnalyticAt ℂ H x → nativeResidual H x=0 := by
  obtain ⟨u,_hu,hpi,heq⟩ := exists_global_pi_realizing_native hU hconn hx₀ hslit hh hode
  exact ⟨(nativeTransform b) u,heq,fun x hx ha => nativeTransform_ode_of_pi u hpi x
    (slit_input_ne_zero hx) hx ha⟩

end WP.Analysis.PainleveRotatedNative
