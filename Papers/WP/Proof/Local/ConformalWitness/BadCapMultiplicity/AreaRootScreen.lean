import Papers.WP.Proof.Local.AreaRootedBalls.SourceLaw
import Papers.WP.Proof.Local.ParabolicMean.Arithmetic
import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.FixedCountLimit

/-! Exact marked area-root integration of a screened finite cap family
on the actual WP model. Joint Borel recognition of the screen is separate. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped UpperHalfPlane ENNReal NNReal
universe v w z i

namespace WP.V5.Local.ConformalWitness.BadCapMultiplicity

open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedBalls WP.V5.MeasuredGeometry
open WP.V5.Local.ParabolicMean WP.External WP.External.HyperbolicPacking

private theorem measurable_realized_count {S : Type*} [MeasurableSpace S]
    (N : S → ℕ) (hN : Measurable N) : Measurable (fun s => (N s : ℝ≥0∞)) :=
  (measurable_of_countable fun n : ℕ => (n : ℝ≥0∞)).comp hN

/-- Given an actual indexed count on a measured ball, integration of the
root-in-core indicators weights each screened cap by its physical core area. -/
theorem actual_surface_ball_screen_mean (C : QuotientClassicalGeometry)
    (Γ : CofiniteSurfaceGroup) (r : ℝ≥0)
    (N : CompactGHP → ℕ) (hN : Measurable N)
    (ι : Type i) [Countable ι] (Core : ι → Set (OrbitSurface Γ.val))
    (hCore : ∀ c, MeasurableSet (Core c))
    (hCount : ∀ q : OrbitSurface Γ.val,
      (N (quotientBallAt C Γ.val q r) : ℝ≥0∞) =
        ∑' c, (Core c).indicator (fun _ => (1 : ℝ≥0∞)) q) :
    (∫⁻ ball, (N ball : ℝ≥0∞) ∂surfaceBallLaw C Γ r) =
      (area Γ.val univ)⁻¹ * ∑' c, area Γ.val (Core c) := by
  rw [surfaceBallLaw_eq_areaRoot,
    lintegral_map (measurable_realized_count N hN) (measurable_quotientBallAt_proved C Γ.val r),
    areaRootLaw, lintegral_smul_measure, smul_eq_mul]
  simp_rw [hCount]
  rw [lintegral_tsum (fun c => ((measurable_const : Measurable (fun _ => (1 : ℝ≥0∞))).indicator
    (hCore c)).aemeasurable)]
  simp only [lintegral_indicator_fun_one, hCore]

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G}
    {A : AmbientRealization H} {hcomplete : CompleteAmbient A}

/-- The original area-rooted WP law uses the same indexed cores, with
physical area normalization on each source surface. -/
theorem actual_wp_ball_screen_mean (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (g n : ℕ) (hs : WP.Stable g n)
    (r : ℝ≥0) (N : CompactGHP → ℕ) (hN : Measurable N)
    (ι : G.Moduli g n (fun _ => 0) → Type i) [∀ X, Countable (ι X)]
    (Core : ∀ X, ι X → Set (OrbitSurface (B.group g n hs X)))
    (hCore : ∀ X c, MeasurableSet (Core X c))
    (hCount : ∀ X (q : OrbitSurface (B.group g n hs X)),
      (N (quotientBallAt C (B.group g n hs X) q r) : ℝ≥0∞) =
        ∑' c, (Core X c).indicator (fun _ => (1 : ℝ≥0∞)) q) :
    (∫⁻ ball, (N ball : ℝ≥0∞) ∂wpBallLaw B C g n hs r) =
      (ENNReal.ofReal (physicalArea g n))⁻¹ *
        ∫⁻ X, ∑' c, area (B.group g n hs X) (Core X c) ∂wpProbability G g n := by
  have hA : (ENNReal.ofReal (physicalArea g n))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (by simp [ENNReal.ofReal_eq_zero, (physicalArea_pos g n hs).not_ge])
  rw [wpBallLaw, Measure.lintegral_bind
    (measurable_sourceBallLaw_proved B C g n hs r).aemeasurable
    (measurable_realized_count N hN).aemeasurable, ← lintegral_const_mul' _ _ hA]
  apply lintegral_congr
  intro X
  rw [sourceBallLaw_eq_surfaceBallLaw,
    actual_surface_ball_screen_mean C (B.cofiniteGroup g n hs X) r N hN
      (ι X) (Core X) (hCore X) (hCount X)]
  change (area (B.group g n hs X) univ)⁻¹ * _ = _
  rw [B.actualArea]
  rfl

open WP.RandomGeometry

/-- The exact original screened root-mean upper bound on the physical
WP source. The only cap data are the genuine screen, core area bound and
its indexing by distinct actual k-cusp planar waists. -/
theorem actual_wp_ball_screen_mean_le (B : SourceBundle A hcomplete)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry) (g n j : ℕ) (hs : WP.Stable g n) (hg : 2 ≤ g)
    (R : ℝ) (r : ℝ≥0) (N : CompactGHP → ℕ) (hN : Measurable N)
    (ι : G.Moduli g n (fun _ => 0) → Type i)
    (Core : ∀ X, ι X → Set (OrbitSurface (B.group g n hs X)))
    (hCore : ∀ X c, MeasurableSet (Core X c))
    (hArea : ∀ X c, area (B.group g n hs X) (Core X c) ≤ ENNReal.ofReal (localFiniteCapArea j))
    (hWaist : ∀ X, ι X ↪ ↥(H.shortPlanar X (j + 2) R))
    (hCount : ∀ X (q : OrbitSurface (B.group g n hs X)),
      (N (quotientBallAt C (B.group g n hs X) q r) : ℝ≥0∞) =
        ∑' c, (Core X c).indicator (fun _ => (1 : ℝ≥0∞)) q) :
    (∫⁻ ball, (N ball : ℝ≥0∞) ∂wpBallLaw B C g n hs r) ≤
      ENNReal.ofReal (localFiniteCapArea j *
        ((∫ X : G.Moduli g n (fun _ => 0), (H.planarCount X (j + 2) R : ℝ) ∂wpProbability G g n) /
          physicalArea g n)) := by
  let (X : G.Moduli g n (fun _ => 0)) : Finite (ι X) :=
    Finite.of_injective (hWaist X) (hWaist X).injective
  rw [actual_wp_ball_screen_mean B C g n hs r N hN ι Core hCore hCount]
  let a := ENNReal.ofReal (localFiniteCapArea j)
  let A := ENNReal.ofReal (physicalArea g n)
  have hA : 0 < physicalArea g n := physicalArea_pos g n hs
  have ha : 0 ≤ localFiniteCapArea j := by unfold localFiniteCapArea; positivity
  have hcount (X : G.Moduli g n (fun _ => 0)) :
      (∑' c, area (B.group g n hs X) (Core X c)) ≤
        a * (H.planarCount X (j + 2) R : ℝ≥0∞) := by
    let : Fintype (ι X) := Fintype.ofFinite (ι X)
    have hc := Fintype.card_le_of_injective (hWaist X) (hWaist X).injective
    have : Fintype.card (ι X) ≤ H.planarCount X (j + 2) R := by
      simpa only [Fintype.card_coe, H.planarCount_eq_card] using hc
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _c : ι X, a := Finset.sum_le_sum (fun c _ => hArea X c)
      _ = a * (Fintype.card (ι X) : ℝ≥0∞) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ ≤ _ := by gcongr
  calc
    _ ≤ A⁻¹ * (∫⁻ X, a * (H.planarCount X (j + 2) R : ℝ≥0∞) ∂wpProbability G g n) :=
      mul_le_mul_of_nonneg_left (lintegral_mono hcount) zero_le
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hi := WP.V5.Stage1.SinglePlanar.single_planar_integrable G T MI (n := n) hg (j + 2) R
      rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_div_of_pos hA,
        ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => by positivity)]
      simp only [ENNReal.ofReal_natCast, div_eq_mul_inv]
      exact mul_left_comm A⁻¹ a _ |>.trans (congrArg (a * ·) (mul_comm _ _))

end WP.V5.Local.ConformalWitness.BadCapMultiplicity
