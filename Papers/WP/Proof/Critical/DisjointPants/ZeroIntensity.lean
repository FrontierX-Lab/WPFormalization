import Papers.WP.Proof.Critical.DisjointPants.CriticalLimit

noncomputable section
set_option maxHeartbeats 0
set_option linter.style.haveILetI false
universe u v w z
namespace WP.V5.Critical.DisjointPants
open WP WP.External WP.RandomGeometry WP.Critical MeasureTheory Filter
open scoped ENNReal Topology

/-- Vanishing root prefactor in the zero-critical-density regime, with no
lower bound on n and no assumption n→∞. Impossible labels vanish literally. -/
lemma prefactor_zero (P : PsiTheory) (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 0))
    (r : ℕ) (hr : 0 < r) :
    Tendsto (fun g => survivingMixedPrefactor P g (n g) r 0) atTop (𝓝 0) := by
  let q : ℕ → ℕ := fun g => max (n g) r
  have hd := surviving_critical_density n 0 hn
  have hq : Tendsto (fun g : ℕ => (q g:ℝ)/g) atTop (𝓝 0) := by
    have hh := hd.max (tendsto_const_div_atTop_nhds_zero_nat (r:ℝ))
    simp only [max_self] at hh
    convert hh using 1
    funext g
    simp only [q,Nat.cast_max,max_div_div_right (Nat.cast_nonneg g)]
  have hv := cusp_removal_critical P r q hq
    (Eventually.of_forall (fun g => le_max_right (n g) r))
  have ht := ((critical_label_scale_zero n hn r hr).mul hv).div_const
    ((2:ℝ)^r*(8*Real.pi^2)^r)
  simp only [zero_mul,zero_div] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with g hg
  by_cases hnr : r ≤ n g
  · have hqg : q g=n g := max_eq_left hnr
    rw [hqg]
    delta survivingMixedPrefactor
    simp only [Nat.add_zero,Nat.sub_zero,Nat.mul_zero]
    have hg0 : (g:ℝ) ≠ 0 := by exact_mod_cast (show g≠0 by omega)
    have hp : (8*Real.pi^2:ℝ)≠0 := by positivity
    rw [mul_pow]
    field_simp
  · have hf : (n g).descFactorial (2*r)=0 := Nat.descFactorial_of_lt (by omega)
    delta survivingMixedPrefactor
    simp [hf]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

lemma count_zero_of_few_cusps {g n r : ℕ} (hg : 2 ≤ g) (hr : 0 < r)
    (hn : n < 2*r) (X : G.Moduli g n (fun _=>0)) (L : ℝ)
    (I : Fin r→Set ℝ) (hIL : ∀i,I i⊆Set.Icc 0 L) :
    windowCount T X L I=0 := by
  classical
  have hc := pantsStarOrbit_card T g n r hg
  rw [Nat.descFactorial_of_lt hn] at hc
  have hc0 : Fintype.card (PantsStarOrbit T g n r)=0 :=
    (Nat.mul_eq_zero.mp hc).resolve_right (by positivity)
  letI : IsEmpty (PantsStarOrbit T g n r) := Fintype.card_eq_zero_iff.mp hc0
  have he := orbitSum_eq_count T (by omega) hr X L I hIL
  have hs : (∑' o : PantsStarOrbit T g n r,T.orbitSum o.val (pantsWindowTest I) X)=0 := by
    exact ENNReal.tsum_eq_zero.mpr (fun o => isEmptyElim o)
  rw [hs] at he
  exact_mod_cast he.symm

include MI in
lemma exact_all_labels {g n r : ℕ} (hg : 3 ≤ g) (L : ℝ)
    (I : Fin r→Set ℝ) (hI : ∀i,MeasurableSet (I i))
    (hIL : ∀i,I i⊆Set.Icc 0 L) :
    (∫⁻ X : G.Moduli g n (fun _=>0), (windowCount T X L I : ℝ≥0∞) ∂wpProbability G g n) =
      ENNReal.ofReal (pantsFixedOrderWindowCut P g n r I) := by
  by_cases hn : 2*r≤n
  · delta pantsFixedOrderWindowCut
    rw [dite_eq_left hn]
    exact windowCount_probability_lintegral T MI hg hn L I hI hIL
  · delta pantsFixedOrderWindowCut
    rw [dite_eq_right hn]
    simp_rw [count_zero_of_few_cusps T (g:=g) (n:=n) (r:=r) (by omega) (by omega) (by omega) _ L I hIL]
    simp

lemma window_cut_zero (P : PsiTheory) (n : ℕ→ℕ)
    (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 0))
    (r : ℕ) (hr : 0<r) (I : Fin r→Set ℝ) (hI : ∀i,MeasurableSet (I i))
    (L : ℝ) (hIL : ∀i,I i⊆Set.Icc 0 L) :
    Tendsto (fun g => pantsFixedOrderWindowCut P g (n g) r I) atTop (𝓝 0) := by
  have hb := (prefactor_zero P n hn r hr).mul_const (pantsWindowWeight r I)
  have he : (fun g => pantsFixedOrderWindowBase P g (n g) r I) =
      fun g => survivingMixedPrefactor P g (n g) r 0 * pantsWindowWeight r I := by
    funext g
    delta pantsFixedOrderWindowBase survivingMixedPrefactor
    simp only [Nat.add_zero,Nat.sub_zero,Nat.mul_zero]
    ring
  rw [←he] at hb
  simp only [zero_mul] at hb
  have hu := hb.const_mul (Real.exp (r*L/2))
  simp only [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hb hu
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with g hg
    by_cases hng : 2*r≤n g
    · exact (pants_fixed_window_cut_bounds P g (n g) r hg hng (by omega) I hI L hIL).1
    · delta pantsFixedOrderWindowCut pantsFixedOrderWindowBase
      simp [hng,Nat.descFactorial_of_lt (by omega : n g<2*r)]
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with g hg
    by_cases hng : 2*r≤n g
    · exact (pants_fixed_window_cut_bounds P g (n g) r hg hng (by omega) I hI L hIL).2
    · delta pantsFixedOrderWindowCut pantsFixedOrderWindowBase
      simp [hng,Nat.descFactorial_of_lt (by omega : n g<2*r)]

include MI in
lemma ordered_disjoint_moments_zero (n : ℕ→ℕ)
    (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 0))
    (r : ℕ) (hr : 0<r) (I : Fin r→Set ℝ) (hI : ∀i,MeasurableSet (I i))
    (L : ℝ) (hIL : ∀i,I i⊆Set.Icc 0 L) :
    Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _=>0),
      (windowCount T X L I : ℝ≥0∞) ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (window_cut_zero P n hn r hr I hI L hIL)
  simp only [ENNReal.ofReal_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (3:ℕ)] with g hg
  exact (exact_all_labels T MI hg L I hI hIL).symm

end WP.V5.Critical.DisjointPants
