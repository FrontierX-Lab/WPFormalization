import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalDepthCapMean
import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.RootMeanLimit

/-! Original uniform depth removal for the X.1 area-rooted count. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped Topology Classical BigOperators ENNReal MatrixGroups UpperHalfPlane
universe v w z

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.SurfaceRooting WP.V5.Local.FrameRight WP.V5.Local.TupleIntegral
open WP.V5.Local.ParabolicMean WP.V5.Local.BorderedSource WP.V5.Local.WordGraphBorel
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.RandomGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}

/-- Uniform smallness of the paper's genuine depth omission on the
original area-rooted WP sequence, at the original unit horocycle. -/
theorem actual_wp_native_root_depth_uniform_small
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (W : ClassicalWPSource SB) (S : ClassicalBorderedSlices W)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (j : ℕ) (d L : ℝ) (hL : 0 ≤ L) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ᶠ m in atTop,
      (∫⁻ Γ, nativeOpenCapRootCount (fun p => waistSideDeepCusp p t) j d L Γ
        ∂surfaceRootedWPLaw SB (gs m) (ns m) (hs m)) < ε := by
  let U (m : ℕ) :=
    (∫ X : G.Moduli (gs m) (ns m) (fun _ => 0), (H.planarCount X (j+2) L : ℝ)
      ∂wpProbability G (gs m) (ns m)) / physicalArea (gs m) (ns m)
  let I := ∫ x in 0..L, localCapWaistDensity P G lam j x
  have hU : Tendsto U atTop (𝓝 I) :=
    actual_fixed_cap_waist_count_mean_tendsto P G H T MI gs ns hs hg lam hlam hd j L hL
  let M : ℝ := |I|+1
  have hIM : I < M := (le_abs_self I).trans_lt (lt_add_one _)
  have hM : ∀ᶠ m in atTop, U m ≤ M := ((tendsto_order.mp hU).2 _ hIM).mono fun _ h => h.le
  have hExp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hDeep : Tendsto (fun t : ℝ => Real.arsinh (Real.exp (-t) / 2)) atTop (𝓝 0) := by
    simpa only [zero_div,Real.arsinh_zero,Function.comp_def] using
      (Real.continuous_arsinh.tendsto (0 / 2)).comp (hExp.div_const 2)
  have hDeep' : ∀ᶠ t : ℝ in atTop, Real.arsinh (Real.exp (-t) / 2) ≤ 1/4 :=
    ((tendsto_order.mp hDeep).2 _ (by norm_num)).mono (fun _ h => h.le)
  have hError : Tendsto (fun t : ℝ => ENNReal.ofReal ((((j : ℝ)+2) * Real.exp (-t)) * M)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul,ENNReal.ofReal_zero,Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hExp.const_mul ((j : ℝ)+2)).mul_const M)
  intro ε hε
  filter_upwards [hDeep',(tendsto_order.mp hError).2 _ hε] with t ht hu
  filter_upwards [hM,hg.eventually_ge_atTop (j+3)] with m hMu hm
  have hBig : 2*ENNReal.ofReal (localFiniteCapArea j) < ENNReal.ofReal (physicalArea (gs m) (ns m)) := by
    have hG : (j : ℝ)+3 ≤ (gs m : ℝ) := by exact_mod_cast hm
    have hN : 0 ≤ (ns m : ℝ) := Nat.cast_nonneg _
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num,
      ←ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply (ENNReal.ofReal_lt_ofReal_iff (physicalArea_pos _ _ (hs m))).mpr
    unfold localFiniteCapArea physicalArea
    calc
      _ = (2*Real.pi) * (2*((j : ℝ)+1)) := by ring
      _ < _ := mul_lt_mul_of_pos_left (by linarith) (by positivity)
  refine (actual_wp_native_root_depth_mean_le T MI W S (hs m) (by omega) j d L t hBig ht).trans_lt ?_
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hMu (by positivity))).trans_lt hu

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
