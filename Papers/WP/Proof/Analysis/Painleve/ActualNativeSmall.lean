import Papers.WP.Proof.Analysis.Painleve.ActualNativeGlobal

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Filter
open WP.External.PainleveAnalytic
open scoped Topology

lemma actualNativeSolution_native_analytic (s : Side) :
    ∀ε : ℝ,0<ε→ε<Real.pi/4→∃R : ℝ,0<R ∧
      AnalyticOnNhd ℂ (actualNativeSolution s) (nativeDomain s ε R) := by
  intro ε hε hεpi
  obtain ⟨R,hR,hs⟩ := nativeDomain_subset_principalLaplaceDomain s ε hε hεpi
  exact ⟨R,hR,(actualNativeSolution_analytic s).mono hs⟩

lemma actualNativeSolution_native_ode (s : Side) (z : ℂ)
    (hz : ∃ε R : ℝ,0<ε ∧ ε<Real.pi/4 ∧ 0<R ∧ z∈nativeDomain s ε R)
    (ha : AnalyticAt ℂ (actualNativeSolution s) z) :
    deriv (deriv (actualNativeSolution s)) z+deriv (actualNativeSolution s) z/z-
      actualNativeSolution s z-(actualNativeSolution s z)^2/2-(392/625:ℂ)/z^4=0 := by
  obtain ⟨ε,R,hε,_hεpi,hR,hz⟩ := hz
  exact actualNativeSolution_ode s z (nativeDomain_coordinate_slit s hε hR hz) ha

lemma actualNativeSolution_native_right_decay (s : Side) :
    ∀ε : ℝ,0<ε→ε<Real.pi/2→∃C R : ℝ,0<C ∧ 0<R ∧
      ∀t φ : ℝ,R≤t→|φ|≤Real.pi/2-ε→
        ‖actualNativeSolution s (ray φ t)‖≤C*Real.rpow t (-4) := by
  intro ε hε hεpi
  obtain ⟨C,R₁,hC,hR₁,hb⟩ := gluedNativeLaplace_native_right_decay s ε hε hεpi
  obtain ⟨R₂,_hR₂,hd⟩ := right_sector_subset_principalLaplaceDomain (nativeBorelSide_abs s) ε hε hεpi
  refine ⟨C,max R₁ R₂,hC,lt_max_of_lt_left hR₁,?_⟩
  intro t φ ht hφ
  rw [actualNativeSolution_eq_laplace s (hd t φ ((le_max_right _ _).trans ht) hφ)]
  exact hb t φ ((le_max_left _ _).trans ht) hφ

/-- An actual instance of all three exact original NativeSmall clauses. The
interior analytic-locus equation is supplied by the realized global PI
function, rather than by an arbitrary totalization of its exterior sum. -/
theorem actualNativeSolution_nativeSmall (s : Side) : NativeSmall s (actualNativeSolution s) where
  analytic := actualNativeSolution_native_analytic s
  ode := actualNativeSolution_native_ode s
  right_decay := actualNativeSolution_native_right_decay s

/-- The same actual native function is eventually the original off-ray
Laplace integral of the already constructed Borel germ, for every original
allowed ray. This does not classify arbitrary small solutions. -/
theorem actualNativeSolution_original_ray (s : Side) (φ : ℝ)
    (hφ : 0<φ) (hφpi : φ<Real.pi/2) :
    ∃ξ₀ : ℝ,0<ξ₀ ∧ ∀ξ : ℝ,ξ₀≤ξ→
      actualNativeSolution s (ξ:ℂ)=laplaceAlong slitBorelH (-sideSign s*φ) ξ := by
  obtain ⟨R₁,hR₁,he⟩ := gluedNativeLaplace_original_ray s φ hφ hφpi
  obtain ⟨R₂,_hR₂,hd⟩ := right_sector_subset_principalLaplaceDomain (nativeBorelSide_abs s)
    (Real.pi/4) (by positivity) (by linarith [Real.pi_pos])
  refine ⟨max R₁ R₂,lt_max_of_lt_left hR₁,?_⟩
  intro ξ hξ
  have hx : (ξ:ℂ)∈principalLaplaceDomain (-sideSign s) := by
    have hh := hd ξ 0 ((le_max_right _ _).trans hξ) (by simp; linarith [Real.pi_pos])
    simpa [ray] using hh
  rw [actualNativeSolution_eq_laplace s hx]
  exact he ξ ((le_max_left _ _).trans hξ)

end WP.Analysis.PainleveBorel
