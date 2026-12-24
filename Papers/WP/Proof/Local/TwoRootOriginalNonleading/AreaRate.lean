import Papers.WP.Proof.Local.TwoRootOriginalNonleading.SourceRate

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups Classical ENNReal Topology
namespace WP.V5.Stage1.PairKernelLimit
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.RawFibre
open WP.V5.Stage1.GlobalPairWP

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)

include S0 in
/-- Dividing by the square of the original physical surface area gives
uniform `O(1/g)` for the actual nonleading contribution. -/
theorem original_two_root_nonleading_area_rate (T : MulticurveTopology.{u,v,w,z} G H)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop,
      ∀ (f : BorelWindowTest R j) (q : BorelWindowTest S k) (K Q : ℝ),
        0 ≤ K → 0 ≤ Q → (∀ t, |f.val t| ≤ K) → (∀ t, |q.val t| ≤ Q) →
        let N := originalWPNonleadingDisjointWindowSum A hcA (hstable := hs m) W0 R S j k
          (fun y => ENNReal.ofReal (extendWindowTest f.val y))
          (fun y => ENNReal.ofReal (extendWindowTest q.val y))
        Measurable N ∧
          ENNReal.ofReal (((2*Real.pi*(2*(gs m : ℝ)-2+(ns m : ℝ)))^2)⁻¹) *
            (∫⁻ X, N X ∂wpProbability G (gs m) (ns m)) ≤
          ENNReal.ofReal (C*K*Q/(gs m : ℝ)) := by
  obtain ⟨C, hC, hRate⟩ := original_two_root_nonleading_wp_rate W0 S0 T R S hR hS j k hj hk
    gs ns hs hg lam hlam hd
  refine ⟨C,hC,?_⟩
  filter_upwards [hRate, hg.eventually_ge_atTop 2] with m hRate hg2
  intro f q K Q hK hQ hf hq
  dsimp only
  obtain ⟨hMeas,hUpper⟩ := hRate f q K Q hK hQ hf hq
  refine ⟨hMeas,?_⟩
  let Aphys := 2*Real.pi*(2*(gs m : ℝ)-2+(ns m : ℝ))
  have hg₂ : (2 : ℝ) ≤ gs m := by exact_mod_cast hg2
  have hgn : (0 : ℝ) < gs m := by linarith
  have hn : (0 : ℝ) ≤ ns m := Nat.cast_nonneg _
  have hP : (1 : ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hA : (gs m : ℝ) ≤ Aphys := by
    unfold Aphys
    calc
      _ ≤ 2*(gs m : ℝ)-2+(ns m : ℝ) := by linarith
      _ = 1*(2*(gs m : ℝ)-2+(ns m : ℝ)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hP (by linarith)
  have hAp : 0 < Aphys := hgn.trans_le hA
  have hFactor : (gs m : ℝ)/Aphys^2 ≤ (1 : ℝ)/(gs m : ℝ) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hAp) hgn).mpr
    have hSquare := mul_le_mul hA hA hgn.le hAp.le
    simpa only [pow_two, one_mul] using hSquare
  change ENNReal.ofReal ((Aphys^2)⁻¹) * _ ≤ _
  apply (mul_le_mul' le_rfl hUpper).trans
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg Aphys))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = C*K*Q*((gs m : ℝ)/Aphys^2) := by ring
    _ ≤ C*K*Q*(1/(gs m : ℝ)) := mul_le_mul_of_nonneg_left hFactor (by positivity)
    _ = _ := by ring

end WP.V5.Stage1.PairKernelLimit
