import Papers.WP.Proof.Geometry.SimpleSmallWaist.PlanarWeights
import Papers.WP.Proof.Geometry.SimpleSmallWaist.NonplanarWeights
import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.Partition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators ENNReal
universe u v w z
namespace WP.V5.Stage1.SmallWaist
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.Stage1.SimpleFirstMean
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include T MI in
lemma simpleSum_nn_measurable {g n : ℕ} (hg : 1≤g) (L : ℝ)
    (f : ℝ→ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => simpleSum H X L f) := by
  simp_rw [simpleSum_eq_three H T hg]
  exact ((planarSum_measurable H T MI hg L f hf).add
    (WP.V5.Stage1.NonseparatingMean.curveSum_measurable T MI L f hf)).add
      (WP.V5.Stage1.PositiveSeparatingMean.curveSum_measurable T MI L f hf)

lemma simpleSum_ofReal_toReal {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (f : ℝ→ℝ) (hf : ∀t,0≤f t) :
    (simpleSum H X L (fun t => ENNReal.ofReal (f t))).toReal=simpleSum H X L f := by
  unfold simpleSum
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl (fun γ _ => ENNReal.toReal_ofReal (hf _))

lemma simpleSum_ofReal_ne_top {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (f : ℝ→ℝ) : simpleSum H X L (fun t => ENNReal.ofReal (f t))≠⊤ :=
  ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top

include T MI in
/-- Actual finite simple catalogs are measurable for every real Borel
weight. No boundedness or desired-integrability premise is introduced. -/
lemma simpleSum_real_measurable {g n : ℕ} (hg : 1≤g) (L : ℝ)
    (f : ℝ→ℝ) (hf : Measurable f) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => simpleSum H X L f) := by
  have hm (q : ℝ→ℝ) (hq : Measurable q) (hqp : ∀t,0≤q t) :
      Measurable (fun X : G.Moduli g n (fun _ => 0) => simpleSum H X L q) := by
    have hh := (simpleSum_nn_measurable H T MI (n:=n) hg L _ (ENNReal.measurable_ofReal.comp hq)).ennreal_toReal
    have he : (fun X : G.Moduli g n (fun _ => 0) =>
        (simpleSum H X L (fun t => ENNReal.ofReal (q t))).toReal)=fun X => simpleSum H X L q := by
      funext X
      exact simpleSum_ofReal_toReal H X L q hqp
    change Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      (simpleSum H X L (fun t => ENNReal.ofReal (q t))).toReal) at hh
    rw [he] at hh
    exact hh
  have hp := hm (fun t => max (f t) 0) (hf.max measurable_const) (fun _ => le_max_right _ _)
  have hn := hm (fun t => max (-f t) 0) (hf.neg.max measurable_const) (fun _ => le_max_right _ _)
  have he : (fun X : G.Moduli g n (fun _ => 0) => simpleSum H X L f)=
      fun X => simpleSum H X L (fun t => max (f t) 0)-simpleSum H X L (fun t => max (-f t) 0) := by
    funext X
    rw [simpleSum,simpleSum,simpleSum,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun γ _ => (positive_negative_identity _).symm)
  rw [he]
  exact hp.sub hn

include T MI in
/-- Genuine uniform ONE-EDGE envelope for the COMPLETE actual simple
catalog and arbitrary nonnegative Borel weights. Planar, nonseparating and
two-positive-genus cases are all integrated from the same G/H/T/MI. -/
theorem simple_weighted_nn_compact_upper (a b : ℝ) (ha : 0<a) :
    ∃C : ℝ,0<C ∧ ∃N : ℕ,∀g : ℕ,N≤g → ∀n : ℕ,
      (n : ℝ)/(g : ℝ)∈Icc a b → ∀L : ℝ,L≤1 → ∀f : ℝ→ℝ≥0∞,Measurable f →
      (∫⁻X : G.Moduli g n (fun _ => 0),simpleSum H X L f ∂wpProbability G g n)≤
        ENNReal.ofReal ((g : ℝ)*C)*(∫⁻t in Icc 0 L,f t*ENNReal.ofReal t) := by
  obtain ⟨Cp,hCp,Np,hNp⟩ := planar_weighted_nn_compact_upper H T MI a b ha
  obtain ⟨Nn,hNn⟩ := nonseparating_weighted_nn_upper T MI
  obtain ⟨K,hK,Ns,hNs⟩ := positive_genus_weighted_nn_upper T MI
  let C : ℝ := Cp+2*Real.exp 1+Real.exp 1*K
  refine ⟨C,by dsimp only [C];positivity,max 3 (max Np (max Nn Ns)),?_⟩
  intro g hg n hn L hL f hf
  have hg3 : 3≤g := (le_max_left _ _).trans hg
  have hg1 : 1≤(g : ℝ) := by exact_mod_cast (by omega : 1≤g)
  have hgNp : Np≤g := (le_max_left _ _).trans ((le_max_right _ _).trans hg)
  have hgNn : Nn≤g := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hg))
  have hgNs : Ns≤g := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hg))
  have hp := hNp g hgNp n hn L hL f hf
  have hnon := hNn g hgNn n L hL f hf
  have hsep := hNs g hgNs n L hL f hf
  have hnon' : (∫⁻X : G.Moduli g n (fun _ => 0),
      WP.V5.Stage1.NonseparatingMean.curveSum T X L f ∂wpProbability G g n)≤
      ENNReal.ofReal ((g : ℝ)*(2*Real.exp 1))*(∫⁻t in Icc 0 L,f t*ENNReal.ofReal t) := by
    apply hnon.trans
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hsep' : (∫⁻X : G.Moduli g n (fun _ => 0),
      WP.V5.Stage1.PositiveSeparatingMean.curveSum T X L f ∂wpProbability G g n)≤
      ENNReal.ofReal ((g : ℝ)*(Real.exp 1*K))*(∫⁻t in Icc 0 L,f t*ENNReal.ofReal t) := by
    apply hsep.trans
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    exact (div_le_self (by positivity : 0≤Real.exp 1*K) hg1).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hg1 (by positivity : 0≤Real.exp 1*K))
  simp_rw [simpleSum_eq_three H T (by omega : 1≤g)]
  have hmP := planarSum_measurable H T MI (g:=g) (n:=n) (by omega) L f hf
  have hmN := WP.V5.Stage1.NonseparatingMean.curveSum_measurable T MI (g:=g) (n:=n) L f hf
  have hsum := lintegral_add_left (μ:=wpProbability G g n) (hmP.add hmN)
    (fun X => WP.V5.Stage1.PositiveSeparatingMean.curveSum T X L f)
  have hpn := lintegral_add_left (μ:=wpProbability G g n) hmP
    (fun X => WP.V5.Stage1.NonseparatingMean.curveSum T X L f)
  simp only [Pi.add_apply] at hsum hpn
  rw [hsum,hpn]
  apply (add_le_add (add_le_add hp hnon') hsep').trans_eq
  rw [←add_mul,←add_mul,←ENNReal.ofReal_add (by positivity) (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  congr 1
  dsimp only [C]
  ring

end WP.V5.Stage1.SmallWaist
