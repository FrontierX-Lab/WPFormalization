import Papers.WP.Proof.Combinatorics.LeadingLimit.Amplitude
import Papers.WP.Proof.Combinatorics.CapParameter.Transfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Stage1.LeadingLimit
open Set Filter WP.External WP.Critical WP.RandomGeometry
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingCandidates
open WP.V5.Stage1.LeadingCompact WP.V5.Stage1.ActualBoundaryGraph
variable {r q : ℕ}

/-- The literal fixed-density source model on ORIGINAL root candidates,
actual fixed selected volumes, physical boundary profiles and planar caps. -/
def fixedModel (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (lam : ℝ) (x : Fin r → ℝ) : ℝ :=
  ∑ root∈leadingCandidates S U h, fixedAmplitude P G S U h d root lam x*
    capProductValue P G (capVertices U root).card (capDegrees S U root) (capLengths S U root x)
      (XR (densityY lam))

/-- Every ORIGINAL leading candidate freezes both its actual cap parameter
and boundary-profile amplitude, without convergence of physical lengths. -/
theorem actual_candidate_model_fixed_density (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (root : Fin q) (hr : root∈leadingCandidates S U h)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L0 : ℝ) (hL0 : 0≤L0) (xs : ℕ → Fin r → ℝ) (hbox : ∀ j e, xs j e∈Icc (0 : ℝ) L0) :
    Tendsto (fun j => sourceAmplitude P G S U h d root (gs j) (ns j) (xs j)/(ns j : ℝ)^U.card*
      capProductValue P G (capVertices U root).card (capDegrees S U root) (capLengths S U root (xs j))
        (primitiveSaddleX (gs j) (ns j))-
      fixedAmplitude P G S U h d root lam (xs j)*
        capProductValue P G (capVertices U root).card (capDegrees S U root) (capLengths S U root (xs j))
          (XR (densityY lam))) atTop (𝓝 (0 : ℝ)) := by
  have hn := cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have hdeg := candidate_cap_degrees_one S hS U hU h root hr
  have hp : ∀ j, 1≤capDegrees S U root j := fun j => by rw [hdeg j]
  have hp2 : ∀ j, capDegrees S U root j≤2 := fun j => by rw [hdeg j];norm_num
  have hL : ∀ j i t, capLengths S U root (xs j) i t∈Icc (0 : ℝ) L0 :=
    fun j i t => original_physical_lengths_box S L0 (xs j) (hbox j) _ t
  have hxc : ∀ᶠ j in atTop, primitiveSaddleX (gs j) (ns j)∈Icc (0 : ℝ) xCritical := by
    filter_upwards [hg.eventually_ge_atTop 1,hn.eventually_ge_atTop 2] with j hgj hnj
    exact ⟨(general_planar_saddle_mem (gs j) (ns j) hgj hnj).1.le,
      (general_planar_saddle_mem (gs j) (ns j) hgj hnj).2.le⟩
  have hx0 := (Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1
  rw [show 2*(lam/2)=lam by ring] at hx0
  have hcap := WP.V5.Stage1.CapParameter.actual_cap_value_parameter_transfer P G
    (capVertices U root).card (capDegrees S U root) hp hp2 L0 hL0
    (fun j => capLengths S U root (xs j)) hL (fun j => primitiveSaddleX (gs j) (ns j))
    (XR (densityY lam)) hxc ⟨hx0.1.le,hx0.2.le⟩ (actual_parent_tendsto_fixed_density gs ns hg lam hlam hd)
  have hamp := actual_amplitude_fixed_density P G S hS U hc h d hRoot hCover root hr gs ns hg lam hlam hd L0 hL0 xs hbox
  obtain ⟨M,_hM,hcapBound⟩ := cap_product_value_uniform_bound P G
    (capVertices U root).card (capDegrees S U root) hp hp2 L0 hL0
  have hcb : ∀ᶠ j in atTop,
      |capProductValue P G (capVertices U root).card (capDegrees S U root) (capLengths S U root (xs j))
        (primitiveSaddleX (gs j) (ns j))|≤M := by
    filter_upwards [hxc] with j hxj
    have hh := hcapBound _ (hL j) _ hxj
    simpa only [abs_of_nonneg hh.1] using hh.2
  obtain ⟨a,b,ha,_hb,hcompact⟩ := actual_parent_eventual_compact gs ns hg lam hlam hd
  obtain ⟨B,_hB,hampBound⟩ := actual_source_amplitudes_bound P G S hS U hc h d hRoot hCover a b ha L0 hL0
  have hab : ∀ᶠ j in atTop, |sourceAmplitude P G S U h d root (gs j) (ns j) (xs j)/(ns j : ℝ)^U.card|≤B := by
    filter_upwards [hcompact,hn.eventually_ge_atTop 1] with j hxj hnj
    have hpw : 0<(ns j : ℝ)^U.card := pow_pos (by exact_mod_cast (show 0<ns j by omega)) _
    rw [abs_div,abs_of_pos hpw]
    exact (div_le_iff₀ hpw).mpr (hampBound _ _ hxj _ (hbox j) root hr)
  have hfb : ∀ᶠ j in atTop, |fixedAmplitude P G S U h d root lam (xs j)|≤B+1 := by
    filter_upwards [hab,Metric.tendsto_nhds.mp hamp 1 (by norm_num)] with j hj hclose
    have hh : |sourceAmplitude P G S U h d root (gs j) (ns j) (xs j)/(ns j : ℝ)^U.card-
        fixedAmplitude P G S U h d root lam (xs j)|<1 := by simpa only [Real.dist_eq,sub_zero] using hclose
    calc
      _ = |sourceAmplitude P G S U h d root (gs j) (ns j) (xs j)/(ns j : ℝ)^U.card-
        (sourceAmplitude P G S U h d root (gs j) (ns j) (xs j)/(ns j : ℝ)^U.card-
          fixedAmplitude P G S U h d root lam (xs j))| := by congr 1;ring
      _ ≤ |sourceAmplitude P G S U h d root (gs j) (ns j) (xs j)/(ns j : ℝ)^U.card|+
          |sourceAmplitude P G S U h d root (gs j) (ns j) (xs j)/(ns j : ℝ)^U.card-
            fixedAmplitude P G S U h d root lam (xs j)| := abs_sub _ _
      _ ≤ B+1 := add_le_add hj hh.le
  have ht := (bdd_le_mul_tendsto_zero' M hcb hamp).add (bdd_le_mul_tendsto_zero' (B+1) hfb hcap)
  simp only [add_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun j => by ring)

/-- The complete original finite leading source model freezes to its
fixed-density formula, in source n^c scale and full moving physical box. -/
theorem actual_leading_model_fixed_density (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L0 : ℝ) (hL0 : 0≤L0) (xs : ℕ → Fin r → ℝ) (hbox : ∀ j e, xs j e∈Icc (0 : ℝ) L0) :
    Tendsto (fun j => leadingModel P G S U h d (gs j) (ns j) (xs j)/(ns j : ℝ)^U.card-
      fixedModel P G S U h d lam (xs j)) atTop (𝓝 (0 : ℝ)) := by
  have ht := tendsto_finsetSum (leadingCandidates S U h) (fun root hr =>
    actual_candidate_model_fixed_density P G S hS U hc h d hRoot hCover root hr gs ns hg lam hlam hd L0 hL0 xs hbox)
  simp only [Finset.sum_const_zero] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro j
  unfold leadingModel fixedModel
  dsimp only
  rw [Finset.sum_div,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro root _hr
  ring

end WP.V5.Stage1.LeadingLimit
