import Papers.WP.Proof.Coefficients.V5LeadingFixedDensity.Boundary
import Papers.WP.Proof.Combinatorics.LeadingCompact.Normalized

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Stage1.LeadingLimit
open Set Filter WP.External WP.Critical WP.RandomGeometry
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingCandidates
open WP.V5.Stage1.LeadingCompact WP.V5.Stage1.MovingRoot WP.V5.Stage1.ProfilePower
variable {r q : ℕ}

/-- The source's fixed-density amplitude after division by n^c, on the
ORIGINAL selected volumes/physical root slots. No root exchange divisor. -/
def fixedAmplitude (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (root : Fin q) (lam : ℝ) (x : Fin r → ℝ) : ℝ :=
  ((XR (densityY lam))^(((∑ i∈U, d i) : ℤ)-(S.degree root : ℤ))*
    (2*Real.pi^2)^(-(r : ℤ))/(∏ i∈U, ((d i).factorial : ℝ)))*rootVolumeProduct P G S U h d x*
      (∏ i, boundaryFactor (densityY lam) (physicalLengths S x root i))

theorem amplitude_over_source_scale (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (root : Fin q) (hdeg : S.degree root=U.card) (g n : ℕ) (hn : 1≤n) (x : Fin r → ℝ) :
    sourceAmplitude P G S U h d root g n x/(n : ℝ)^U.card=
      ((primitiveSaddleX g n)^(((∑ i∈U, d i) : ℤ)-(S.degree root : ℤ))*
        (2*Real.pi^2)^(-(r : ℤ))/(∏ i∈U, ((d i).factorial : ℝ)))*rootVolumeProduct P G S U h d x*
          parentBoundaryProduct g n (physicalLengths S x root) := by
  have hnne : (n : ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have hpdeg : (n : ℝ)^(S.degree root)=(n : ℝ)^U.card := congrArg (fun k => (n : ℝ)^k) hdeg
  unfold sourceAmplitude
  rw [hpdeg]
  field_simp [hnne]

/-- Actual source amplitudes/n^c freeze to the fixed-density formula,
even for arbitrary moving ORIGINAL edge lengths in the complete box.
All limiting and compactness conditions are proved from n/g→lambda>0. -/
theorem actual_amplitude_fixed_density (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (root : Fin q) (hr : root∈leadingCandidates S U h)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L0 : ℝ) (hL0 : 0≤L0) (xs : ℕ → Fin r → ℝ) (hbox : ∀ j e, xs j e∈Icc (0 : ℝ) L0) :
    Tendsto (fun j => sourceAmplitude P G S U h d root (gs j) (ns j) (xs j)/(ns j : ℝ)^U.card-
      fixedAmplitude P G S U h d root lam (xs j)) atTop (𝓝 (0 : ℝ)) := by
  let x0 : ℝ := XR (densityY lam)
  let s : ℤ := ((∑ i∈U, d i) : ℤ)-(S.degree root : ℤ)
  let Q : ℝ := (2*Real.pi^2)^(-(r : ℤ))/(∏ i∈U, ((d i).factorial : ℝ))
  have hQ : 0<Q := by dsimp only [Q];positivity
  have hx0 := (Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1
  rw [show 2*(lam/2)=lam by ring] at hx0
  have hx0ne : x0≠0 := hx0.1.ne'
  have hpow := (actual_parent_tendsto_fixed_density gs ns hg lam hlam hd).zpow₀ s (Or.inl hx0ne)
  have hpdiff : Tendsto (fun j => (primitiveSaddleX (gs j) (ns j))^s-x0^s) atTop (𝓝 (0 : ℝ)) := by
    simpa only [x0,sub_self] using hpow.sub_const (x0^s)
  have hY (j : ℕ) : densityY ((ns j : ℝ)/(gs j : ℝ))∈Icc (0 : ℝ) y₀ := by
    have hh := (Analysis.densityY_spec ((ns j : ℝ)/(gs j : ℝ)) (by positivity)).1
    exact ⟨hh.1,hh.2.le⟩
  have hY0 : densityY lam∈Icc (0 : ℝ) y₀ := by
    have hh := (Analysis.densityY_spec lam hlam.le).1
    exact ⟨hh.1,hh.2.le⟩
  have hprofile := moving_boundary_product_difference (S.degree root) L0
    (fun j => physicalLengths S (xs j) root)
    (fun j i => original_physical_lengths_box S L0 (xs j) (hbox j) root i)
    (fun j => densityY ((ns j : ℝ)/(gs j : ℝ))) (densityY lam) hY hY0
    (actual_densityY_tendsto_fixed_density gs ns lam hlam hd)
  obtain ⟨B,_hB,hbound⟩ := boundaryFactor_product_uniform_compact_bound (S.degree root) L0
  have hpb : ∀ᶠ j in atTop, |parentBoundaryProduct (gs j) (ns j) (physicalLengths S (xs j) root)|≤B := by
    apply Eventually.of_forall
    intro j
    unfold parentBoundaryProduct
    rw [abs_of_pos (zero_lt_one.trans_le (one_le_boundaryFactor_product _ _))]
    exact hbound _ (hY j) _ (fun i => original_physical_lengths_box S L0 (xs j) (hbox j) root i)
  have ht1 := bdd_le_mul_tendsto_zero' B hpb hpdiff
  have ht2 := hprofile.const_mul (x0^s)
  have hinner := ht1.add ht2
  simp only [mul_zero,add_zero] at hinner
  let R : ℝ := Q*(rootBoxConstant P G S U h d L0+1)
  have hRb : ∀ᶠ j in atTop, |Q*rootVolumeProduct P G S U h d (xs j)|≤R := by
    apply Eventually.of_forall
    intro j
    have hh := actual_rootVolumeProduct_box P G S U h d hRoot L0 hL0 (xs j) (hbox j)
    rw [abs_of_nonneg (mul_nonneg hQ.le hh.1)]
    exact mul_le_mul_of_nonneg_left (hh.2.trans (by linarith)) hQ.le
  have ht := bdd_le_mul_tendsto_zero' R hRb hinner
  apply ht.congr'
  have hn := cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  filter_upwards [hn.eventually_ge_atTop 1] with j hnj
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have hdeg := candidate_root_degree S hS U hU h hCover root hr
  rw [amplitude_over_source_scale P G S U h d root hdeg _ _ hnj]
  unfold fixedAmplitude parentBoundaryProduct
  dsimp only [s,Q,x0]
  ring

end WP.V5.Stage1.LeadingLimit
