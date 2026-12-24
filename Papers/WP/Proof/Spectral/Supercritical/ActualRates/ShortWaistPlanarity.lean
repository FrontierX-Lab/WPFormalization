import Papers.WP.Proof.Statements.V5.DenseGeometry.Parameters
import Papers.WP.Proof.RandomGeometry.PrimitivePlanarScale
import Papers.WP.Proof.RandomGeometry.PrimitiveNonplanarRare
import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.MeanBounds

/-! The measurable short-waist planarity estimate of Appendix L.2
at the literal shrinking length in (17.4). -/
noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates
open WP WP.External WP.RandomGeometry WP.V5.DenseGeometry
open Filter Set MeasureTheory
open scoped ENNReal _root_.Topology

/-- The same physical short-waist exceptional event at any
    nonnegative shrinking length window. -/
theorem actual_short_waist_planarity_at_shrinking_length
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hδ₀ : ∀ᶠ g in atTop, 0 ≤ δ g) :
    ∃ D : ℝ, 0 < D ∧
      ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
        (∀ g, MeasurableSet (Bad g)) ∧
        Tendsto (fun g => (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 0) ∧
        ∀ᶠ g in atTop,
          (wpProbability G g (n g)).real (Bad g) ≤ D*(δ g)^2 ∧
          ∀ X ∉ Bad g, ∀ c : H.Primitive g (n g) X,
            H.length c ≤ δ g → H.planarSide c ≠ none := by
  let μ g := wpProbability G g (n g)
  let E₁ (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    {X | 1 ≤ primitiveNonseparatingWindowSum T X (δ g)}
  let E₂ (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    {X | 1 ≤ primitiveSeparatingWindowSum T X (δ g)}
  let Bad g := E₁ g ∪ E₂ g
  have hMeas (g : ℕ) : MeasurableSet (Bad g) :=
    (measurableSet_le measurable_const (primitiveNonseparatingWindowSum_measurable T MI (δ g))).union
      (measurableSet_le measurable_const (primitiveSeparatingWindowSum_measurable T MI (δ g)))
  obtain ⟨K,hK,N₁,hSep⟩ := WP.V5.Stage1.PositiveSeparatingMean.count_lintegral_uniform_inverse_genus T MI
  obtain ⟨N₂,hNonsep⟩ := primitive_nonseparating_volume_ratio_bound P
  let D := Real.exp 1*(1+K)
  have hD : 0 < D := by dsimp [D]; positivity
  have hbound : ∀ᶠ g in atTop, (μ g).real (Bad g) ≤ D*(δ g)^2 := by
    filter_upwards [eventually_ge_atTop (3:ℕ),eventually_ge_atTop N₁,eventually_ge_atTop N₂,
      hδ.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)),
      hδ₀] with g hg hN₁ hN₂ hδ₁ hδ₀
    let _ := wpProbability_isFinite G g (n g)
    have hge : (1:ℝ) ≤ g := by exact_mod_cast (show 1≤g by omega)
    have hExp : Real.exp (δ g) ≤ Real.exp 1 := Real.exp_le_exp.mpr hδ₁.le
    let r := volumeModel P (g-1) (n g+2)/volumeModel P g (n g)
    have hr : r ≤ 2 := (hNonsep g hN₂ (n g)).2
    have hE₁ : (μ g).real (E₁ g) ≤ Real.exp 1*(δ g)^2 := by
      have hs := meas_le_lintegral₀ (μ := μ g)
        (primitiveNonseparatingWindowSum_measurable T MI (δ g)).aemeasurable
        (s := E₁ g) (fun _ h => h)
      have hb := primitiveNonseparating_probability_lintegral_upper T MI hg _ hδ₀
        (hNonsep g hN₂ (n g)).1
      have hnum : Real.exp (δ g)*r*((δ g)^2/2) ≤ Real.exp 1*(δ g)^2 := by
        calc
          _ = (Real.exp (δ g)*(δ g)^2)*(r/2) := by ring
          _ ≤ (Real.exp (δ g)*(δ g)^2)*1 :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hExp (sq_nonneg _)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((hs.trans hb).trans (ENNReal.ofReal_le_ofReal hnum))).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
    have hE₂ : (μ g).real (E₂ g) ≤ Real.exp 1*(δ g)^2*K := by
      have hs := meas_le_lintegral₀ (μ := μ g)
        (primitiveSeparatingWindowSum_measurable T MI (δ g)).aemeasurable
        (s := E₂ g) (fun _ h => h)
      have hb := hSep g hN₁ (n g) (δ g) hδ₀
      have hnum : Real.exp (δ g)*((δ g)^2/2)*K/(g:ℝ) ≤ Real.exp 1*(δ g)^2*K := by
        calc
          _ = (Real.exp (δ g)*(δ g)^2)*(K/(2*(g:ℝ))) := by ring
          _ ≤ (Real.exp (δ g)*(δ g)^2)*K :=
            mul_le_mul_of_nonneg_left (div_le_self hK.le (by linarith)) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hExp (sq_nonneg _)) hK.le
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((hs.trans hb).trans (ENNReal.ofReal_le_ofReal hnum))).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
    exact ((measureReal_union_le _ _).trans (add_le_add hE₁ hE₂)).trans_eq (by dsimp [D]; ring)
  have hlim := (hδ.pow 2).const_mul D
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero] at hlim
  refine ⟨D,hD,Bad,hMeas,squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) hbound hlim,?_⟩
  have hc : 0 < 2*Real.arsinh 1 := mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr zero_lt_one)
  filter_upwards [hbound,eventually_ge_atTop (1:ℕ),hδ.eventually (eventually_lt_nhds hc),
    hδ₀] with g hg hpos hcδ hδ₀
  refine ⟨hg,?_⟩
  intro X hX c hlen hnop
  rcases primitive_short_nonplanar_cases T C hpos X c (hlen.trans_lt hcδ) hnop with h | h
  · exact hX (Or.inl (primitiveNonseparatingWindowSum_ge_one_of_exists T X _ hδ₀ ⟨c,hlen,h⟩))
  · exact hX (Or.inr (primitiveSeparatingWindowSum_ge_one_of_exists T X _ hδ₀ ⟨c,hlen,h⟩))

/-- The actual WP exceptional event for nonplanar short waists has probability
at most a constant times δ², at δ = Q^(-1/10). -/
theorem actual_short_waist_planarity_high_probability
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop) (C_M : ℝ) :
    let δ g := (supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) C_M).1
    ∃ (D : ℝ), 0 < D ∧
      ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
        (∀ g, MeasurableSet (Bad g)) ∧
        Tendsto (fun g => (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 0) ∧
        ∀ᶠ g in atTop,
          (wpProbability G g (n g)).real (Bad g) ≤ D*(δ g)^2 ∧
          ∀ X ∉ Bad g, ∀ c : H.Primitive g (n g) X,
            H.length c ≤ δ g → H.planarSide c ≠ none := by
  dsimp only
  let δ (g : ℕ) := (supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) C_M).1
  have hδ : Tendsto δ atTop (𝓝 0) := by
    apply ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp
      (primitive_planar_scale_tendsto_atTop n hn)).congr'
    exact Eventually.of_forall (fun g => by
      dsimp [δ,supercriticalCutoffs]
      rw [neg_div])
  exact actual_short_waist_planarity_at_shrinking_length T C MI n δ hδ
    ((primitive_planar_scale_tendsto_atTop n hn).eventually_gt_atTop 0 |>.mono
      (fun _ h => Real.rpow_nonneg h.le _))

end WP.V5.Stage1.SupercriticalActualRates
