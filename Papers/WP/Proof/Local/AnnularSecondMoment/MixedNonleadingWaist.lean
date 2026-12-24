import Papers.WP.Proof.Local.ActualAnnularSimpleMean.OriginalWaistRates
import Papers.WP.Proof.Local.OuterSignedCarrierWP.Outer

/-! Pairs involving an individually nonleading annular waist already have
linear unnormalized mixed mass. Bounding the full product includes all
disjoint pairs in this branch and keeps any shared boundary waist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000

universe v w z
open Set Filter MeasureTheory
open scoped Classical BigOperators ENNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.AnnularVariance
open WP.External WP.External.HyperbolicPacking WP.V5.OuterSigned
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.ParabolicMean WP.V5.AnnularMean WP.V5.RawFibre
open WP.V5.Stage1.CoherentLift

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)

/-- Genuine cyclic contribution from the two individual nonleading waist
classes, on the same original moduli point as the nonannular fibre. -/
def actualNonleadingWaistSum {g n : ℕ} (hs : WP.Stable g n) (L : ℝ) (q : ℝ → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  actualWaistClassSum A hc W0 hs (fun D => D.components = 1) L q X +
    actualWaistClassSum A hc W0 hs (fun D => D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) L q X

include MI S0 in
/-- On the original WP surfaces, the unnormalized pair mass involving one
nonleading annular waist and any nonannular root is O(g), uniformly over
bounded Borel kernels. Both factors use the same surface and physical area. -/
theorem original_mixed_nonleading_waist_pair_linear_bound
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam))
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (j : ℕ) (hj : 0 < j) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop,
      ∀ (f : (Fin j → PSL2) → ℝ≥0∞), Measurable f →
      ∀ (q : ℝ → ℝ≥0∞), Measurable q → ∀ K J : ℝ, 0 ≤ K → 0 ≤ J →
        (∀ a, f a ≤ ENNReal.ofReal K) → (∀ t, q t ≤ ENNReal.ofReal J) →
        let value (X : G.Moduli (gs m) (ns m) (fun _ => 0)) :=
          sourceNN (A.model (gs m) (ns m) X) (hc (gs m) (ns m) X)
            (SB.regularity (gs m) (ns m) (hs m) X) R j f *
              actualNonleadingWaistSum A hc W0 (hs m) L q X
        Measurable value ∧
          (∫⁻ X, value X ∂wpProbability G (gs m) (ns m)) ≤
            ENNReal.ofReal (C*K*J*(gs m : ℝ)) := by
  obtain ⟨M,hM⟩ := sourceNN_uniform_bound.{0,w} R hR
  obtain ⟨D,hD,hBound⟩ := original_nonleading_waist_count_uniform_bound A hc T MI W0 S0 gs ns hs hg L hL
  let a := 2*Real.pi*(3+lam)
  have ha : 0 < a := by dsimp only [a]; positivity
  refine ⟨(M:ℝ)^j*a*D+1,by positivity,?_⟩
  have hRatio : ∀ᶠ m in atTop, (ns m : ℝ)/(gs m : ℝ) < lam+1 :=
    hd.eventually (gt_mem_nhds (by linarith : lam < lam+1))
  filter_upwards [hg.eventually_ge_atTop 3,hRatio,hBound] with m hgm hr hCount
  intro f hf q hq K J hK hJ hbF hbQ
  let g := gs m
  let n := ns m
  let st := hs m
  let μ := wpProbability G g n
  let B := A.model g n
  let V (X : G.Moduli g n (fun _ => 0)) :=
    sourceNN (B X) (hc g n X) (SB.regularity g n st X) R j f
  let U (X : G.Moduli g n (fun _ => 0)) :=
    actualWaistClassSum A hc W0 st (fun D => D.components = 1) L (fun _ => (1 : ℝ)) X +
      actualWaistClassSum A hc W0 st (fun D => D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) L (fun _ => (1 : ℝ)) X
  have h11 : (g,n) ≠ (1,1) := fun h => by have he := (Prod.mk.inj h).1; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have he := (Prod.mk.inj h).1; omega
  have hmV : Measurable V :=
    measurable_sourceNN A hc st T W0 S0 (sourceCuspEquiv W0 g n st)
      (sourceCuspEquiv_labels W0 g n st) h11 h20 R hR j hj f hf
  have hW := original_annular_classes_nn_mean A hc T MI W0 S0 st h11 h20 L q hq
  refine ⟨hmV.mul (hW.1.add hW.2.1),?_⟩
  have hg₀ : (0:ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hArea : physicalArea g n ≤ a*g := by
    have hn : (n:ℝ) < (lam+1)*(g:ℝ) := (div_lt_iff₀ hg₀).mp hr
    unfold physicalArea a
    rw [mul_assoc (2*Real.pi) (3+lam) (g : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [hn]
  have hB (X : G.Moduli g n (fun _ => 0)) :
      (B X).surface.area univ ≤ ENNReal.ofReal (a*g) := by
    rw [← SB.area_eq_source g n st X,SB.actualArea g n st X]
    exact ENNReal.ofReal_le_ofReal hArea
  have hV (X : G.Moduli g n (fun _ => 0)) :
      V X ≤ ENNReal.ofReal ((M : ℝ)^j*K*(a*g)) := by
    have h := hM (B X) (hc g n X) (SB.regularity g n st X)
      (chosenSourceLift (B X).surface) j f (ENNReal.ofReal K) hbF
    refine h.trans ?_
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]
    exact mul_le_mul' le_rfl (hB X)
  have hU₀ (X : G.Moduli g n (fun _ => 0)) : 0 ≤ U X := by
    unfold U actualWaistClassSum
    exact add_nonneg (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
      (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
  have hCountU : Integrable U μ ∧ (∫ X, U X ∂μ) ≤ D := hCount
  have hU (X : G.Moduli g n (fun _ => 0)) :
      actualNonleadingWaistSum A hc W0 st L q X ≤ ENNReal.ofReal J * ENNReal.ofReal (U X) := by
    have hi (C : MulticurveCutData n 1 → Prop) :
        actualWaistClassSum A hc W0 st C L q X ≤ ENNReal.ofReal J *
          ENNReal.ofReal (actualWaistClassSum A hc W0 st C L (fun _ => (1 : ℝ)) X) := by
      unfold actualWaistClassSum
      rw [ENNReal.ofReal_sum_of_nonneg,Finset.mul_sum]
      · apply Finset.sum_le_sum
        intro σ _
        split_ifs
        · simpa only [ENNReal.ofReal_one,mul_one] using hbQ _
        · rw [ENNReal.ofReal_zero,mul_zero]
      · intro σ _
        split_ifs <;> norm_num
    unfold actualNonleadingWaistSum U
    rw [ENNReal.ofReal_add, mul_add]
    · exact add_le_add (hi _) (hi _)
    all_goals
      unfold actualWaistClassSum
      exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have hReal : (∫⁻ X, ENNReal.ofReal (U X) ∂μ) ≤ ENNReal.ofReal D := by
    rw [← ofReal_integral_eq_lintegral_ofReal hCountU.1 (Eventually.of_forall hU₀)]
    exact ENNReal.ofReal_le_ofReal hCountU.2
  let c := ENNReal.ofReal ((M : ℝ)^j*K*(a*g))*ENNReal.ofReal J
  calc
    _ ≤ ∫⁻ X, c * ENNReal.ofReal (U X) ∂μ := by
      apply lintegral_mono
      intro X
      exact (mul_le_mul' (hV X) (hU X)).trans_eq (mul_assoc _ _ _).symm
    _ = c * ∫⁻ X, ENNReal.ofReal (U X) ∂μ := by
      exact lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    _ ≤ c * ENNReal.ofReal D := mul_le_mul' le_rfl hReal
    _ ≤ _ := by
      dsimp only [c]
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hprod : 0 ≤ K*J*(g:ℝ) := by positivity
      nlinarith only [hprod]

end WP.V5.Local.AnnularVariance
