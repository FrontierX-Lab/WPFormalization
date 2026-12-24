import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.NonleadingDense
import Papers.WP.Proof.Spectral.Huang.ActualJointAllocation.NonleadingPositive

/-! Summing the finite-density order-g estimate over the exact original
nonleading physical two-carrier stratum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped BigOperators Classical ENNReal _root_.Topology

namespace WP.V5.AHPairWindows
open WP WP.External WP.Critical WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.Stage1 WP.V5.Stage1.JointTopology WP.V5.AHJointKernel
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.AHJointAllocation

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  (Slices : ClassicalBorderedSlices W₀) (M : HuangBorderedModuliFamily.{u,v,w} G)
  (N : NativeBorderedFamilySource Slices M) (Top : MulticurveTopology.{u,v,w,z} G H)

include W₀ Slices N in
/-- All nonleading physical cuts contribute at most order g in the
original normalized WP law, for any two nonnegative supported tests. -/
theorem original_nonleading_huang_cut_volume_positive_bound
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop (𝓝 lam))
    (f q : ℝ → ℝ) (T B C : ℝ) (hf : HuangTest f T B) (hq : HuangTest q T C)
    (hfn : ∀ t, 0 ≤ f t) (hqn : ∀ t, 0 ≤ q t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in atTop,
      ENNReal.ofReal ((cuspVolume G (gs i) (ns i))⁻¹) *
        originalHuangDisjointCutStratumVolume M Top false (gs i) (ns i) f q T ≤
      ENNReal.ofReal (K * (gs i : ℝ)) := by
  let m := eulerCap (4 * T)
  let W := 2 * T
  have hW : 0 ≤ W := by unfold W; exact mul_nonneg (by norm_num) hf.1
  let I := Σ a : Fin (m + 3), Σ b : Fin (m + 3), SlotPattern (a.val + b.val)
  have hFamily (t : I) := actual_nonleading_orbital_pattern_positive_bound
    W₀ Slices M N m t.2.2 gs ns hg lam hlam hd f q T T B C W hW hf hq hfn hqn
  choose C₀ hConst hEach using hFamily
  let K := ∑ t : I, C₀ t
  have hK : 0 ≤ K := Finset.sum_nonneg (fun t _ => hConst t)
  let D := nonleadingWindowBudget T
  have hD : 0 ≤ D := nonleading_window_budget_nonnegative T hf.1
  refine ⟨K * D, mul_nonneg hK hD, ?_⟩
  have hAll := (eventually_all_finite (I := (univ : Set I)) Set.finite_univ).mpr
    (fun t _ => hEach t)
  filter_upwards [hAll, hg.eventually_ge_atTop (2 * (m + 2) + 1)] with i hi hgi
  let α := ENNReal.ofReal ((cuspVolume G (gs i) (ns i))⁻¹)
  let η := K * (gs i : ℝ)
  have hη : 0 ≤ η := mul_nonneg hK (Nat.cast_nonneg _)
  have hBound := nonleading_stratum_volume_bound_of_patterns W₀ Slices M N Top
    (gs i) (ns i) f q T B C hf hq hgi α η hη (fun {k1 k2} p x hx => by
      let t : I := ⟨k1, k2, p⟩
      have hUpper : C₀ t ≤ K :=
        Finset.single_le_sum (fun t _ => hConst t) (Finset.mem_univ t)
      exact (hi t (mem_univ _) x hx).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hUpper (Nat.cast_nonneg _))))
  exact hBound.trans_eq (by congr 1; dsimp [D, η]; ring)

end WP.V5.AHPairWindows
