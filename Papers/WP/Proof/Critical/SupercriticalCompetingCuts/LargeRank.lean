import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.ManyShort

noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.CompetingCuts
open WP WP.External WP.Critical WP.RandomGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- Genuine actual multi-edge common boundaries in the LARGE-r branch,
with the original total-area consequence of the cut-ratio bound. All ranks,
all cusp distributions and both side genera remain unrestricted. -/
def largeTwoSideEvent (g n : ℕ) (M u : ℝ) : Set (G.Moduli g n (fun _ => 0)) :=
  {X | ∃ r : ℕ, 2 ≤ r ∧ (g:ℝ)/2 < r ∧ ∃ o : T.Orbit g n r,
    TwoSide (T.cut o) ∧ ∃ f : Fin r → H.Primitive g n X,
      T.orbitMem o X f ∧ (∑i,H.length (f i)) ≤ Real.pi*(M+2)*u*(g:ℝ)}

/-- The original large-r connected-boundary event is O_M(u²/g), uniformly
in EVERY cusp count. Actual geodesic counting, cut functoriality and scalar
MI are used; there is no stochastic or rare-event assumption. -/
theorem large_twoSide_probability_uniform (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, 3 ≤ g₀ ∧ ∀ g : ℕ, g₀ ≤ g →
      ∀ n : ℕ, ∀ u ∈ Ioc (0:ℝ) 1,
      wpProbability G g n (largeTwoSideEvent T g n M u) ≤
        ENNReal.ofReal (C*u^2/(g:ℝ)) := by
  obtain ⟨N,hRatio⟩ := primitive_nonseparating_volume_ratio_bound P
  let A : ℝ := 4*Real.pi*(M+2)
  have hA : 0 < A := by dsimp [A];positivity
  let C : ℝ := 4*Real.exp A*A^2
  have hC : 0 < C := by dsimp [C];positivity
  refine ⟨C,hC,max 3 N,le_max_left _ _,?_⟩
  intro g hg n u hu
  have hg3 : 3 ≤ g := (le_max_left _ _).trans hg
  have hgR : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  let L : ℝ := A*u
  have hL : 0 < L := mul_pos hA hu.1
  obtain ⟨hV,hR⟩ := hRatio g ((le_max_right _ _).trans hg) n
  have hMean : (∫⁻X,primitiveNonseparatingWindowSum T X L ∂wpProbability G g n) ≤
      ENNReal.ofReal (Real.exp L*L^2) := by
    apply (primitiveNonseparating_probability_lintegral_upper T MI (g:=g) (n:=n)
      hg3 L hL.le hV).trans
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_left hR
      (mul_nonneg (Real.exp_pos L).le (sq_nonneg L))
    nlinarith
  have hm : AEMeasurable (primitiveNonseparatingWindowSum T (g:=g) (n:=n) · L)
      (wpProbability G g n) := (primitiveNonseparatingWindowSum_measurable T MI L).aemeasurable
  have hprob : wpProbability G g n (largeTwoSideEvent T g n M u) ≤
      ∫⁻X, ENNReal.ofReal (4/(g:ℝ))*primitiveNonseparatingWindowSum T X L ∂wpProbability G g n := by
    apply meas_le_lintegral₀ (measurable_const.aemeasurable.mul hm)
    intro X hX
    obtain ⟨r,hr,hRank,o,hD,f,hf,hLength⟩ := hX
    have hb := large_twoSide_nonseparating_count T RG M u hM hu.1 hr hRank o hD X f hf hLength
    change ENNReal.ofReal ((g:ℝ)/4) ≤ primitiveNonseparatingWindowSum T X L at hb
    calc
      _ = ENNReal.ofReal (4/(g:ℝ))*ENNReal.ofReal ((g:ℝ)/4) := by
        rw [←ENNReal.ofReal_mul (by positivity),show (4/(g:ℝ))*((g:ℝ)/4)=1 by field_simp]
        simp
      _ ≤ _ := mul_le_mul' le_rfl hb
  calc
    _ ≤ _ := hprob
    _ = ENNReal.ofReal (4/(g:ℝ))*
        (∫⁻X,primitiveNonseparatingWindowSum T X L ∂wpProbability G g n) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (4/(g:ℝ))*ENNReal.ofReal (Real.exp L*L^2) := mul_le_mul' le_rfl hMean
    _ = ENNReal.ofReal ((4/(g:ℝ))*(Real.exp L*L^2)) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hLA : L ≤ A := by dsimp [L];nlinarith [hu.2]
      calc
        _ ≤ (4/(g:ℝ))*(Real.exp A*L^2) := by gcongr
        _ = _ := by dsimp [C,L];ring

end WP.V5.CompetingCuts
