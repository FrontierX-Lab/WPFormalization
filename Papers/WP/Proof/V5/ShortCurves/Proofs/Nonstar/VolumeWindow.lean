import Papers.WP.Proof.V5.ShortCurves.Proofs.Nonstar.ScalarPowers
import Papers.WP.Proof.RandomGeometry.PantsFixedOrderAsymptoticsMoments
import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarIntegralAsymptotics

noncomputable section
namespace WP.V5.Stage1.ShortNonstar
open Set Filter RandomGeometry
open scoped Topology BigOperators

lemma finite_shift_volume_upper (P : PsiTheory) (K : ℕ) (n : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) :
    ∀ᶠ g in atTop, ∀ s : ℕ, s ≤ K →
      ((2*Real.pi^2)*(n g : ℝ)/primitiveSaddleX g (n g))^s *
        volumeModel P g (n g-s)/volumeModel P g (n g) ≤ 2 := by
  have he (s : Fin (K+1)) : ∀ᶠ g in atTop,
      ((2*Real.pi^2)*(n g : ℝ)/primitiveSaddleX g (n g))^s.val *
        volumeModel P g (n g-s.val)/volumeModel P g (n g) ≤ 2 :=
    ((general_planar_fixed_volume_ratio P s.val n hn).eventually
      (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono (fun _ h => h.le)
  filter_upwards [Filter.eventually_all.mpr he] with g hg
  intro s hs
  exact hg ⟨s,by omega⟩

lemma scaled_windows_subset (r : ℕ) (q : ℝ) (lo hi : Fin r → ℝ)
    (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i ≤ hi i) :
    ∀ i, generalPlanarStarScaledWindows r q lo hi i ⊆
      Icc 0 ((1+∑ j, hi j)/Real.sqrt q) :=
  pants_scaled_window_subset_cap q lo hi hlo hhi

lemma window_cap_pos (r : ℕ) (lo hi : Fin r → ℝ)
    (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i ≤ hi i) :
    0 < 1+∑ i, hi i := by
  have hsum := Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) =>
    (hlo i).trans (hhi i))
  linarith

/-- Explicit fixed finite-cut coefficient and physical-window constant. -/
def nonstarConstant (P : PsiTheory) (r K : ℕ) (T : ℝ) : ℝ :=
  ((r+1)^(2*r+K) : ℕ) *
    (Real.exp (r : ℝ)*(generalPlanarZeroVolumeCap P (K+2*r))^r) *
    (2*(max 1 (2*Real.pi^2)⁻¹)^K*(2*T^2)^r)

lemma nonstarConstant_pos (P : PsiTheory) (r K : ℕ) (T : ℝ) (hT : 0 < T) :
    0 < nonstarConstant P r K T := by
  have hQ := generalPlanarZeroVolumeCap_pos P (K+2*r)
  have hM : 0 < max (1 : ℝ) (2*Real.pi^2)⁻¹ :=
    zero_lt_one.trans_le (le_max_left _ _)
  unfold nonstarConstant
  positivity

end WP.V5.Stage1.ShortNonstar
