import Papers.WP.Proof.Geometry.SimpleSmallWaist.CompactDensity
import Papers.WP.Proof.Geometry.SimpleSmallWaist.OneEdgeKernel
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Weighted.SignedMean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators ENNReal
universe u v w z
namespace WP.V5.Stage1.SmallWaist
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include T MI in
lemma planar_type_weighted_nn {g n : ℕ} (hg : 2≤g) (hvol : 0<volumeModel P g n)
    (k : ℕ) (hk : 2≤k) (hkn : k≤n) (L : ℝ) (f : ℝ→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻X : G.Moduli g n (fun _ => 0),typeSum H X k L f ∂wpProbability G g n)=
      ∫⁻t in Icc 0 L,f t*ENNReal.ofReal (t*
        ((n.descFactorial k : ℝ)/(volumeModel P g n*(k.factorial : ℝ)))*
        oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t) := by
  have hs : Stable g n := by unfold Stable;omega
  have hmass : G.wpMeasure g n (fun _ => 0) univ=ENNReal.ofReal (volumeModel P g n) := by
    rw [←WP.Geometry.cuspVolume_eq_volumeModel P G g n hs]
    exact (ENNReal.ofReal_toReal (G.finite_volume g n _ hs (fun _ => le_rfl))).symm
  let c : ℝ := (n.descFactorial k : ℝ)/(volumeModel P g n*(k.factorial : ℝ))
  have hc : 0≤c := by dsimp only [c];positivity
  have hcoef : (G.wpMeasure g n (fun _ => 0) univ)⁻¹*
      (Fintype.card (GeneralPlanarStarOrbit T g n 1 (fun _ => k)) : ℝ≥0∞)=ENNReal.ofReal c := by
    rw [hmass,←ENNReal.ofReal_inv_of_pos hvol]
    rw [←ENNReal.ofReal_natCast]
    change ENNReal.ofReal ((volumeModel P g n)⁻¹)*
      ENNReal.ofReal (Fintype.card (GeneralPlanarStarOrbit T g n 1 (fun _ => k)) : ℝ)=_
    rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hvol.le)]
    congr 1
    rw [generalPlanarStarOrbit_card_real T g n 1 (fun _ => k) hg (fun _ => hk)]
    simp only [Fin.sum_univ_one,Fin.prod_univ_one,c,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [typeSum_lintegral H T MI hg k hk hkn L f hf,hcoef,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _ht
  calc
    _ = f t*(ENNReal.ofReal c*ENNReal.ofReal
        (oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t*t)) := by ring
    _ = _ := by
      rw [←ENNReal.ofReal_mul hc]
      congr 1
      congr 1
      dsimp only [c]
      ring

include T MI in
/-- The COMPLETE actual planar sum has the literal ALL-k physical density
for arbitrary nonnegative Borel weights, without any bounded-test premise. -/
theorem planar_weighted_nn_density {g n : ℕ} (hg : 2≤g) (hvol : 0<volumeModel P g n)
    (L : ℝ) (f : ℝ→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻X : G.Moduli g n (fun _ => 0),planarSum H X L f ∂wpProbability G g n)=
      ∫⁻t in Icc 0 L,f t*ENNReal.ofReal (t*planarCutDensity P g n t) := by
  simp_rw [planarSum_eq_sum]
  rw [lintegral_finsetSum _ (fun k _ => typeSum_measurable H T MI (by omega) k L f hf)]
  let term (k : ℕ) (t : ℝ) : ℝ := if 2≤k then
    (n.descFactorial k : ℝ)/(volumeModel P g n*(k.factorial : ℝ))*
      oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t else 0
  have hterm (k : ℕ) : Measurable (fun t => f t*ENNReal.ofReal (t*term k t)) := by
    apply hf.mul
    apply ENNReal.measurable_ofReal.comp
    apply Continuous.measurable
    unfold term
    split_ifs
    · unfold oneBoundaryEnd boundaryVolumeModel
      fun_prop
    · simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  calc
    _ = ∑k∈Finset.range (n+1),∫⁻t in Icc 0 L,f t*ENNReal.ofReal (t*term k t) := by
      apply Finset.sum_congr rfl
      intro k hkn
      have hkn' : k≤n := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hkn
      by_cases hk : 2≤k
      · rw [planar_type_weighted_nn H T MI hg hvol k hk hkn' L f hf]
        apply lintegral_congr
        intro t
        simp only [term,ite_eq_left hk]
        congr 1
        congr 1
        ring
      · simp only [typeSum_zero_of_unstable H _ k (Or.inl (by omega)) L f,
          term,ite_eq_right hk,mul_zero,ENNReal.ofReal_zero,lintegral_zero]
    _ = ∫⁻t in Icc 0 L,∑k∈Finset.range (n+1),f t*ENNReal.ofReal (t*term k t) :=
      (lintegral_finsetSum _ (fun k _ => hterm k)).symm
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      change (∑k∈Finset.range (n+1),f t*ENNReal.ofReal (t*term k t))=
        f t*ENNReal.ofReal (t*planarCutDensity P g n t)
      rw [←Finset.mul_sum,←ENNReal.ofReal_sum_of_nonneg]
      · congr 1
        congr 1
        unfold planarCutDensity
        change (∑k∈Finset.range (n+1),t*term k t)=t*(∑k∈Finset.range (n+1),term k t)
        exact (Finset.mul_sum _ _ _).symm
      · intro k hk
        unfold term
        split_ifs with hk2
        · have hroot := oneBoundaryEnd_nonneg P G g (n-k) (by unfold Stable;omega) t ht.1
          have hcap := oneBoundaryEnd_nonneg P G 0 k (by unfold Stable;omega) t ht.1
          exact mul_nonneg ht.1 (mul_nonneg (mul_nonneg
            (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hvol.le (Nat.cast_nonneg _))) hroot) hcap)
        · simp

include T MI in
/-- Compact-density uniform envelope for actual arbitrary nonnegative
Borel planar weights. The ALL-k density bound is proved, not supplied. -/
theorem planar_weighted_nn_compact_upper (a b : ℝ) (ha : 0<a) :
    ∃C : ℝ,0<C ∧ ∃N : ℕ,∀g : ℕ,N≤g → ∀n : ℕ,
      (n : ℝ)/(g : ℝ)∈Icc a b → ∀L : ℝ,L≤1 → ∀f : ℝ→ℝ≥0∞,Measurable f →
      (∫⁻X : G.Moduli g n (fun _ => 0),planarSum H X L f ∂wpProbability G g n)≤
        ENNReal.ofReal ((g : ℝ)*C)*(∫⁻t in Icc 0 L,f t*ENNReal.ofReal t) := by
  obtain ⟨C,hC,N,hN⟩ := planar_density_compact_upper P G a b ha 1 (by norm_num)
  obtain ⟨M,hM⟩ := primitive_nonseparating_volume_ratio_bound P
  refine ⟨C,hC,max 2 (max N M),?_⟩
  intro g hg n hn L hL f hf
  have hg2 : 2≤g := (le_max_left _ _).trans hg
  have hgN : N≤g := (le_max_left _ _).trans ((le_max_right _ _).trans hg)
  have hgM : M≤g := (le_max_right _ _).trans ((le_max_right _ _).trans hg)
  have hgp : 0<(g : ℝ) := by exact_mod_cast (by omega : 0<g)
  rw [planar_weighted_nn_density H T MI hg2 (hM g hgM n).1 L f hf]
  calc
    _ ≤ ∫⁻t in Icc 0 L,f t*ENNReal.ofReal t*ENNReal.ofReal ((g : ℝ)*C) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      have hb := (div_le_iff₀ hgp).mp ((le_abs_self _).trans (hN g hgN n hn t ⟨ht.1,ht.2.trans hL⟩))
      rw [ENNReal.ofReal_mul ht.1,mul_assoc]
      apply mul_le_mul' le_rfl
      apply mul_le_mul' le_rfl
      apply ENNReal.ofReal_le_ofReal
      simpa only [mul_comm] using hb
    _ = _ := by
      simp_rw [mul_comm (_*_) (ENNReal.ofReal ((g : ℝ)*C))]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end WP.V5.Stage1.SmallWaist
