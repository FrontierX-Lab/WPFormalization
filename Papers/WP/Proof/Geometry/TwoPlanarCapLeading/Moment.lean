import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.RealMI

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v w z
namespace WP.V5.Stage1.TwoPlanarCaps
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.LeadingLimit
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include MI in
lemma leading_weighted_eventually_integrable (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (F : (Fin 2→ℝ)→ℝ) (hF : Measurable F) (C : ℝ)
    (hbound : ∀R∈Icc (0 : Fin 2→ℝ) (fun _ => L),|F R|≤C) :
    ∀ᶠj in atTop,Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) => weightedSum H T X L F)
      (wpProbability G (gs j) (ns j)) := by
  have hn := cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  filter_upwards [hg.eventually_ge_atTop 3,hn.eventually_ge_atTop 1] with j hgj hnj
  exact weightedSum_integrable H T MI hgj hnj L F hF C hbound

include MI in
/-- Actual leading TWO-CAP ordered-pair mean at g^2 scale. The finite
all-cap MI, physical Cauchy coefficient and internally proved root/tail
factorization have all been supplied by proof, not by result fields. -/
theorem leading_weighted_moment_limit (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0≤L) (F : (Fin 2→ℝ)→ℝ) (hF : Measurable F) (C : ℝ)
    (hbound : ∀R∈Icc (0 : Fin 2→ℝ) (fun _ => L),|F R|≤C) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),weightedSum H T X L F ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)^2)
      atTop (𝓝 (∫R in Icc (0 : Fin 2→ℝ) (fun _ => L),F R*limitingDensity P G lam R*(R 0*R 1))) := by
  have hn := cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  have ht := weighted_density_limit P G gs ns hg lam hlam hd L hL F hF C hbound
  apply ht.congr'
  filter_upwards [hg.eventually_ge_atTop 3,hn.eventually_ge_atTop 1] with j hgj hnj
  rw [weightedSum_mean H T MI hgj hnj L F hF C hbound,integral_div]

include MI in
/-- The actual ordered leading second coefficient is the PRODUCT of the
two original single-edge coefficients, at fixed physical lengths and with
all finite cusp allocations retained. There is no division by two. -/
theorem leading_product_moment_limit (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0≤L) (f : Fin 2→ℝ→ℝ) (hf : ∀i,Measurable (f i)) (C : Fin 2→ℝ)
    (hbound : ∀i,∀t∈Icc (0 : ℝ) L,|f i t|≤C i) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
        weightedSum H T X L (fun R => f 0 (R 0)*f 1 (R 1)) ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)^2)
      atTop (𝓝 ((∫t in Icc 0 L,f 0 t*t*positivePlanarDensity P G lam t)*
        (∫t in Icc 0 L,f 1 t*t*positivePlanarDensity P G lam t))) := by
  have hF : Measurable (fun R : Fin 2→ℝ => f 0 (R 0)*f 1 (R 1)) :=
    ((hf 0).comp (measurable_pi_apply 0)).mul ((hf 1).comp (measurable_pi_apply 1))
  have hC : 0≤C 0 := (abs_nonneg (f 0 0)).trans (hbound 0 0 ⟨le_rfl,hL⟩)
  have hb : ∀R∈Icc (0 : Fin 2→ℝ) (fun _ => L),|f 0 (R 0)*f 1 (R 1)|≤C 0*C 1 := by
    intro R hR
    rw [abs_mul]
    exact mul_le_mul (hbound 0 _ ⟨hR.1 0,hR.2 0⟩) (hbound 1 _ ⟨hR.1 1,hR.2 1⟩) (abs_nonneg _) hC
  have ht := leading_weighted_moment_limit H T MI gs ns hg lam hlam hd L hL _ hF _ hb
  rw [limiting_product_integral P G lam L f] at ht
  exact ht

end WP.V5.Stage1.TwoPlanarCaps
