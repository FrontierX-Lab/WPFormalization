import Papers.WP.Proof.Analysis.Painleve.CCH.NativeConeDecayCalculus

/-! Any two original NativeSmall solutions have a genuinely flat difference
on every closed right cone. Equality of the functions is not asserted. -/
noncomputable section
namespace WP.Analysis.PainleveNativeAsymptotic
open WP.External.PainleveAnalytic

lemma native_difference_equation (h g : ℂ → ℂ) (z : ℂ)
    (ha : AnalyticAt ℂ h z) (ga : AnalyticAt ℂ g z)
    (he : deriv (deriv h) z + deriv h z / z - h z - (h z) ^ 2 / 2 -
      (392 / 625 : ℂ) / z ^ 4 = 0)
    (ge : deriv (deriv g) z + deriv g z / z - g z - (g z) ^ 2 / 2 -
      (392 / 625 : ℂ) / z ^ 4 = 0) :
    h z - g z = iteratedDeriv 2 (fun w => h w - g w) z +
      iteratedDeriv 1 (fun w => h w - g w) z / z - (h z + g z) * (h z - g z) / 2 := by
  rw [iteratedDeriv_fun_sub (n := 2) ha.contDiffAt ga.contDiffAt,
    iteratedDeriv_fun_sub (n := 1) ha.contDiffAt ga.contDiffAt]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  linear_combination -he + ge

theorem nativeSmall_flat_step (s t : Side) (h g : ℂ → ℂ)
    (hn : NativeSmall s h) (gn : NativeSmall t g) (m : ℕ)
    (hm : ConeDecay m (fun z => h z - g z)) : ConeDecay (m + 2) (fun z => h z - g z) := by
  have ha := (nativeSmall_cone_analytic s h hn).sub (nativeSmall_cone_analytic t g gn)
  have h2 := hm.iteratedDeriv ha 2
  have h1 : ConeDecay (m + 2) (fun z => iteratedDeriv 1 (fun w => h w - g w) z / z) := by
    convert (hm.iteratedDeriv ha 1).div_id using 1
  have hp : ConeDecay (m + 2) (fun z => (h z + g z) * (h z - g z) / 2) :=
    (((nativeSmall_cone_decay s h hn).add (nativeSmall_cone_decay t g gn)).mul hm).div_two.weaken
      (by omega)
  have hb := (h2.add h1).sub hp
  intro c hc hc1
  obtain ⟨C,R,hC,hR,hb⟩ := hb c hc hc1
  obtain ⟨S,hS,hs⟩ := nativeSmall_cone_data s h hn c hc hc1
  obtain ⟨T,hT,ht⟩ := nativeSmall_cone_data t g gn c hc hc1
  refine ⟨C,max R (max S T),hC,lt_max_of_lt_left hR,?_⟩
  intro z hz hzcone
  obtain ⟨haz,hez⟩ := hs z ((le_max_left _ _).trans ((le_max_right _ _).trans hz)) hzcone
  obtain ⟨gaz,gez⟩ := ht z ((le_max_right _ _).trans ((le_max_right _ _).trans hz)) hzcone
  dsimp only
  rw [native_difference_equation h g z haz gaz hez gez]
  exact hb z ((le_max_left _ _).trans hz) hzcone

/-- Flatness is deduced by repeated use of the original two scalar ODEs
and true scaled Cauchy estimates; it is never added as an input. -/
theorem nativeSmall_difference_flat (s t : Side) (h g : ℂ → ℂ)
    (hn : NativeSmall s h) (gn : NativeSmall t g) (m : ℕ) :
    ConeDecay m (fun z => h z - g z) := by
  have hi : ∀ n : ℕ, ConeDecay (4 + 2 * n) (fun z => h z - g z) := by
    intro n
    induction n with
    | zero =>
      exact (nativeSmall_cone_decay s h hn).sub (nativeSmall_cone_decay t g gn)
    | succ n ih =>
      convert nativeSmall_flat_step s t h g hn gn (4 + 2 * n) ih using 1
  exact (hi m).weaken (by omega)

theorem nativeSmall_difference_derivative_flat (s t : Side) (h g : ℂ → ℂ)
    (hn : NativeSmall s h) (gn : NativeSmall t g) (m j : ℕ) :
    ConeDecay (m + j) (iteratedDeriv j (fun z => h z - g z)) :=
  (nativeSmall_difference_flat s t h g hn gn m).iteratedDeriv
    ((nativeSmall_cone_analytic s h hn).sub (nativeSmall_cone_analytic t g gn)) j

end WP.Analysis.PainleveNativeAsymptotic
