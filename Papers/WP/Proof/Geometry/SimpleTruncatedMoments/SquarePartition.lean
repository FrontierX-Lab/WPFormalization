import Papers.WP.Proof.Geometry.SimpleTruncatedMoments.Definitions
import Papers.WP.Proof.Geometry.OtherDisjointPairRemainder.Waist
import Papers.WP.Proof.Geometry.IntersectingSimplePairRemainder.Waist
import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.Waist

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators Topology
universe u v w z
namespace WP.V5.Stage1.SimpleTruncatedMoments
open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.V5.Local.Joint WP.V5.Stage1.SimplePairs
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)

/-- Exact disjoint split on the SAME original finite ordered pairs. The
leading class and its proved actual complement share no exchange factor. -/
lemma disjoint_split {g n : ℕ} (hg : 1≤g) (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (F : (Fin 2→ℝ)→ℝ) :
    selectedSum H X L (Disjoint H T) F=
      WP.V5.Stage1.TwoPlanarCaps.weightedSum H T X L F+
        WP.V5.Stage1.OtherDisjointPairs.weightedSum H T X L F := by
  unfold WP.V5.Stage1.TwoPlanarCaps.weightedSum WP.V5.Stage1.OtherDisjointPairs.weightedSum selectedSum
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [WP.V5.Stage1.OtherDisjointPairs.remaining_iff_not_leading H T hg p]
  by_cases hl : WP.V5.Stage1.TwoPlanarCaps.Leading H T p
  · have hd := WP.V5.Stage1.TwoPlanarCaps.leading_disjoint H T p hl
    simp only [hd,hl,true_and,not_true_eq_false,ite_true,ite_false,add_zero]
  · by_cases hd : Disjoint H T p <;> simp [hl,hd]

/-- The complete literal square: diagonal, two-cap leading, ALL other
disjoint pairs and intersecting pairs. W may have either sign. -/
theorem square_partition {g n : ℕ} (hg : 1≤g) (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (f : ℝ→ℝ) :
    (WP.V5.Stage1.SimpleFirstMean.simpleSum H X L f)^2=
      diagonalWeightSum H X L f f+
      WP.V5.Stage1.TwoPlanarCaps.weightedSum H T X L (fun x => f (x 0)*f (x 1))+
      WP.V5.Stage1.OtherDisjointPairs.weightedSum H T X L (fun x => f (x 0)*f (x 1))+
      WP.V5.Stage1.IntersectingPairs.weightedSum H T X L (fun x => f (x 0)*f (x 1)) := by
  rw [simpleSquare_eq_three H T X L f,disjoint_split H T hg X L]
  unfold WP.V5.Stage1.IntersectingPairs.weightedSum
  ring

variable (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain) (MI : MirzakhaniIntegration G H T)

include B MI in
/-- Integrability of the ACTUAL complete square follows from the four
proved catalogues. No second moment is given as a source premise. -/
theorem square_eventually_integrable_and_mean (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0≤L) (f : ℝ→ℝ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀t∈Icc (0 : ℝ) L,|f t|≤C) :
    ∀ᶠj in atTop,Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      (WP.V5.Stage1.SimpleFirstMean.simpleSum H X L f)^2) (wpProbability G (gs j) (ns j)) ∧
    (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),(WP.V5.Stage1.SimpleFirstMean.simpleSum H X L f)^2 ∂wpProbability G (gs j) (ns j))=
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),diagonalWeightSum H X L f f ∂wpProbability G (gs j) (ns j))+
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),WP.V5.Stage1.TwoPlanarCaps.weightedSum H T X L (fun x => f (x 0)*f (x 1)) ∂wpProbability G (gs j) (ns j))+
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),WP.V5.Stage1.OtherDisjointPairs.weightedSum H T X L (fun x => f (x 0)*f (x 1)) ∂wpProbability G (gs j) (ns j))+
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),WP.V5.Stage1.IntersectingPairs.weightedSum H T X L (fun x => f (x 0)*f (x 1)) ∂wpProbability G (gs j) (ns j)) := by
  have hC : 0≤C := (abs_nonneg (f 0)).trans (hbound 0 ⟨le_rfl,hL⟩)
  have hF : Measurable (fun x : Fin 2→ℝ => f (x 0)*f (x 1)) :=
    (hf.comp (measurable_pi_apply 0)).mul (hf.comp (measurable_pi_apply 1))
  have hb : ∀x : Fin 2→ℝ,(∀i,x i∈Icc (0 : ℝ) L) → |f (x 0)*f (x 1)|≤C*C := by
    intro x hx
    rw [abs_mul]
    exact mul_le_mul (hbound _ (hx 0)) (hbound _ (hx 1)) (abs_nonneg _) hC
  have hd := diagonalWeightSum_eventually_integrable H T MI gs ns hg L hL f f hf hf C C hbound hbound
  have hl := WP.V5.Stage1.TwoPlanarCaps.leading_weighted_eventually_integrable H T MI gs ns hg lam hlam hdensity
    L _ hF (C*C) (fun x hx => hb x (fun i => ⟨hx.1 i,hx.2 i⟩))
  obtain ⟨_M,_hM,ho⟩ := WP.V5.Stage1.OtherDisjointPairs.weighted_linear_bound H T MI gs ns hg lam hlam hdensity L hL _ hF (C*C) hb
  obtain ⟨_N,_hN,hi⟩ := WP.V5.Stage1.IntersectingPairs.weighted_linear_bound H T A AC B MI gs ns hg lam hlam hdensity L hL f f hf hf C C hbound hbound
  filter_upwards [hg.eventually_ge_atTop 1,hd,hl,ho,hi] with j hgj hdj hlj hoj hij
  have he : (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) => (WP.V5.Stage1.SimpleFirstMean.simpleSum H X L f)^2)=
      fun X => diagonalWeightSum H X L f f+
        WP.V5.Stage1.TwoPlanarCaps.weightedSum H T X L (fun x => f (x 0)*f (x 1))+
        WP.V5.Stage1.OtherDisjointPairs.weightedSum H T X L (fun x => f (x 0)*f (x 1))+
        WP.V5.Stage1.IntersectingPairs.weightedSum H T X L (fun x => f (x 0)*f (x 1)) := by
    funext X;exact square_partition H T hgj X L f
  constructor
  · rw [he]
    exact ((hdj.add hlj).add hoj.1).add hij.1
  · have h1 := integral_add hdj hlj
    have h2 := integral_add (hdj.add hlj) hoj.1
    have h3 := integral_add ((hdj.add hlj).add hoj.1) hij.1
    simp only [Pi.add_apply] at h1 h2 h3
    rw [he,h3,h2,h1]

end WP.V5.Stage1.SimpleTruncatedMoments
