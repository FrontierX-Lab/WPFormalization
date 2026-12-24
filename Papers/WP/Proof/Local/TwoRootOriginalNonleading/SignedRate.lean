import Papers.WP.Proof.Local.TwoRootOriginalNonleading.AreaRate
import Papers.WP.Proof.Local.TwoCarrierSignedSpatial.Printed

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
open WP.V5.Stage1.GlobalPairWP WP.V5.Stage1.PairSigned

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)

/-- The real, signed nonleading two-root contribution is the polarization
of the four genuine nonleading physical window sums. The same original
cut, ordering factors and root budgets occur in all four terms. -/
def originalNonleadingDisjointSignedSum {g n : ℕ} (hs : WP.Stable g n)
    (R S : ℝ) (j k : ℕ) (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (X : G.Moduli g n (fun _ => 0)) : ℝ :=
  let nn (f0 : BorelWindowTest R j) (q0 : BorelWindowTest S k) :=
    (originalWPNonleadingDisjointWindowSum A hcA (hstable := hs) W0 R S j k
      (fun y => ENNReal.ofReal (extendWindowTest f0.val y))
      (fun y => ENNReal.ofReal (extendWindowTest q0.val y)) X).toReal
  nn f q - nn f (negWindowTest q) - nn (negWindowTest f) q + nn (negWindowTest f) (negWindowTest q)

include S0 in
/-- The actual signed nonleading W.4(ii) contribution is integrable, and
its WP absolute first moment satisfies the uniform two-root `O(g)` bound. -/
theorem original_two_root_nonleading_signed_wp_rate (T : MulticurveTopology.{u,v,w,z} G H)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop,
      ∀ (f : BorelWindowTest R j) (q : BorelWindowTest S k) (K Q : ℝ),
        0 ≤ K → 0 ≤ Q → (∀ t, |f.val t| ≤ K) → (∀ t, |q.val t| ≤ Q) →
        let N := originalNonleadingDisjointSignedSum W0 (hs m) R S j k f q
        Integrable N (wpProbability G (gs m) (ns m)) ∧
          (∫ X, |N X| ∂wpProbability G (gs m) (ns m)) ≤ C * (gs m : ℝ) * K * Q := by
  obtain ⟨C,hC,hRate⟩ := original_two_root_nonleading_wp_rate W0 S0 T R S hR hS j k hj hk
    gs ns hs hg lam hlam hd
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [hRate] with m hm
  intro f q K Q hK hQ hf hq
  let mu := wpProbability G (gs m) (ns m)
  let B := C * (gs m : ℝ) * K * Q
  have hB : 0 ≤ B := by unfold B; positivity
  let E (f0 : BorelWindowTest R j) (q0 : BorelWindowTest S k) :=
    originalWPNonleadingDisjointWindowSum A hcA (hstable := hs m) W0 R S j k
      (fun y => ENNReal.ofReal (extendWindowTest f0.val y))
      (fun y => ENNReal.ofReal (extendWindowTest q0.val y))
  have hPart (f0 : BorelWindowTest R j) (q0 : BorelWindowTest S k)
      (hf0 : ∀ t, |f0.val t| ≤ K) (hq0 : ∀ t, |q0.val t| ≤ Q) :
      Integrable (fun X => (E f0 q0 X).toReal) mu ∧
        (∫ X, (E f0 q0 X).toReal ∂mu) ≤ B := by
    obtain ⟨hM,hI⟩ := hm f0 q0 K Q hK hQ hf0 hq0
    have hFin : (∫⁻ X, E f0 q0 X ∂mu) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI
    refine ⟨integrable_toReal_of_lintegral_ne_top hM.aemeasurable hFin,?_⟩
    rw [integral_toReal hM.aemeasurable (ae_lt_top hM hFin), ← ENNReal.toReal_ofReal hB]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
  have hf' : ∀ t, |(negWindowTest f).val t| ≤ K := by
    intro t
    simpa only [negWindowTest, abs_neg] using hf t
  have hq' : ∀ t, |(negWindowTest q).val t| ≤ Q := by
    intro t
    simpa only [negWindowTest, abs_neg] using hq t
  obtain ⟨i1,b1⟩ := hPart f q hf hq
  obtain ⟨i2,b2⟩ := hPart f (negWindowTest q) hf hq'
  obtain ⟨i3,b3⟩ := hPart (negWindowTest f) q hf' hq
  obtain ⟨i4,b4⟩ := hPart (negWindowTest f) (negWindowTest q) hf' hq'
  let N := originalNonleadingDisjointSignedSum W0 (hs m) R S j k f q
  have hInt : Integrable N mu := ((i1.sub i2).sub i3).add i4
  change Integrable N mu ∧ _
  refine ⟨hInt,?_⟩
  calc
    (∫ X, |N X| ∂mu) ≤ ∫ X, (E f q X).toReal + (E f (negWindowTest q) X).toReal +
        (E (negWindowTest f) q X).toReal + (E (negWindowTest f) (negWindowTest q) X).toReal ∂mu := by
      apply integral_mono hInt.abs (((i1.add i2).add i3).add i4)
      intro X
      change |(E f q X).toReal - (E f (negWindowTest q) X).toReal -
        (E (negWindowTest f) q X).toReal + (E (negWindowTest f) (negWindowTest q) X).toReal| ≤
        (E f q X).toReal + (E f (negWindowTest q) X).toReal +
          (E (negWindowTest f) q X).toReal + (E (negWindowTest f) (negWindowTest q) X).toReal
      have h1 : 0 ≤ (E f q X).toReal := ENNReal.toReal_nonneg
      have h2 : 0 ≤ (E f (negWindowTest q) X).toReal := ENNReal.toReal_nonneg
      have h3 : 0 ≤ (E (negWindowTest f) q X).toReal := ENNReal.toReal_nonneg
      have h4 : 0 ≤ (E (negWindowTest f) (negWindowTest q) X).toReal := ENNReal.toReal_nonneg
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ 4 * B := by
      have h12 := integral_add i1 i2
      have h123 := integral_add (i1.add i2) i3
      have h1234 := integral_add ((i1.add i2).add i3) i4
      simp only [Pi.add_apply] at h123 h1234
      rw [h1234, h123, h12]
      linarith
    _ = _ := by unfold B; ring

end WP.V5.Stage1.PairKernelLimit
