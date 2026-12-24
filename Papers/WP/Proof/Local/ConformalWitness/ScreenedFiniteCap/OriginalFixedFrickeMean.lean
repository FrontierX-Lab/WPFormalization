import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeBall
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalFrickeFibreCount
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalPlanarCapMean
import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.RootMeanLimit
import Papers.WP.Proof.Local.FrameAreaTransport.Upright

/-! The sharp upper bound in (X.3) for each actual compact cap screen. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal BigOperators Topology
universe v w z

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.BorderedSource WP.V5.Local.FN
open WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedBalls WP.V5.MeasuredGeometry
open WP.V5.Local.ParabolicMean WP.RandomGeometry WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.V5.Local.InvariantLaw

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}

private theorem twice_capArea_lt_physicalArea (j g n : ℕ) (hg : j+3 ≤ g) :
    2 * ENNReal.ofReal (localFiniteCapArea j) < ENNReal.ofReal (physicalArea g n) := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hg' : (j : ℝ) + 3 ≤ (g : ℝ) := by exact_mod_cast hg
  have h : 2 * ((j : ℝ) + 1) < 2 * (g : ℝ) - 2 + (n : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : 0 < physicalArea g n := by
    unfold physicalArea
    exact mul_pos (by positivity) (lt_of_le_of_lt (by positivity) h)
  apply (ENNReal.ofReal_lt_ofReal_iff hp).mpr
  unfold localFiniteCapArea physicalArea
  calc
    _ = (2 * Real.pi) * (2 * ((j : ℝ) + 1)) := by ring
    _ < _ := mul_lt_mul_of_pos_left h (by positivity)

/-- The sharp (X.3) bound holds at every valid choice of retained radius.
The observable reads the same distinct physical caps on the original
finite and limiting pointed laws. -/
theorem actual_intrinsic_fricke_screen_ball_mean_le
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) [IsFiniteMeasure η]
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m))
    (hpos : ∀ m, G.wpMeasure (gs m) (ns m) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hdens : Tendsto (fun m => cuspDensity (gs m) (ns m)) atTop (𝓝 lam))
    (hAnnealed : AnnealedAt SB C lam (unframedQuotientLaw C η))
    (j : ℕ) {hst : WP.Stable 0 (j+3)}
    (ref : ClassicalWPTypeSource SB 0 (j+3) hst)
    (Z : Set (Fin (j+3))) (σ : Set (TotalModuli ref.referencePeripheral Z))
    (hσ : MeasurableSet σ)
    (d L t D : ℝ) (hL : 0 ≤ L) (ht : 0 ≤ t) (hD : 0 ≤ D)
    (hBound : FrickeScreenRetainedBound ref.referencePeripheral Z σ (j+2) d L t D) :
    ∃ (r : ℝ≥0) (N : CompactGHP → ℕ), (r : ℝ) = D+L+2 ∧ Measurable N ∧
      (∀ Γ, N (quotientBall C Γ r) =
        intrinsicRootFrickeWaistCount ref.referencePeripheral Z σ (j+2) d L t (2*D+L) Γ) ∧
      (∫⁻ Γ, (N (quotientBall C Γ r) : ℝ≥0∞) ∂η) ≤
        ENNReal.ofReal (localFiniteCapArea j * ∫ x in 0..L, localCapWaistDensity P G lam j x) := by
  obtain ⟨m,b,hb⟩ := exists_actual_fricke_reference_generators ref
  let r : ℝ≥0 := ⟨D+L+2,by positivity⟩
  obtain ⟨K,N,hN,hK,hBall⟩ := intrinsic_rooted_fricke_count_has_Borel_ball_observable
    ref.referencePeripheral Z σ C b hb hσ (j+2) d L t D ht hD hL hBound r rfl
  have hTV := hAnnealed.2 gs ns hs hpos hg hdens r
  rw [unframedQuotientLaw_ballLaw] at hTV
  refine ⟨r,N,rfl,hN,hBall,?_⟩
  apply actual_fixed_screen_mean_le_of_ball_tv SB T MI C η gs ns hs hg lam hlam hdens
    j L hL r N hN K hK hTV
  filter_upwards [hg.eventually_ge_atTop (j+3)] with m hm
  refine actual_wp_planar_cap_screen_mean_le T MI W0 S C (hs m) (by omega) j L r
    (twice_capArea_lt_physicalArea j (gs m) (ns m) hm) N hN ?_
  intro X q
  let Γ := SB.group (gs m) (ns m) (hs m) X
  obtain ⟨x,hx⟩ := (Quotient.mk_surjective : Function.Surjective (projection Γ)) q
  let f := frameProjection Γ (FrameArea.uprightFrame x)
  have hf : frameBase Γ f = q := by
    rw [frameBase_projection,FrameArea.uprightFrame_smul_I]
    exact hx
  rw [← hf,quotientBallAt_frameBase_eq C Γ f r,hBall]
  exact original_wp_frame_intrinsic_fricke_count_le_planar_fibres A hc W0 (hs m) X
    j ref Z σ f d L t (2*D+L)

/-- For a compact screen the expected number of actual unoriented waists
is at most physical cap area times the limiting one-waist intensity. -/
theorem actual_intrinsic_fricke_screen_mean_le
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) [IsFiniteMeasure η]
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m))
    (hpos : ∀ m, G.wpMeasure (gs m) (ns m) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hdens : Tendsto (fun m => cuspDensity (gs m) (ns m)) atTop (𝓝 lam))
    (hAnnealed : AnnealedAt SB C lam (unframedQuotientLaw C η))
    (j : ℕ) {hst : WP.Stable 0 (j+3)}
    (ref : ClassicalWPTypeSource SB 0 (j+3) hst)
    (Z : Set (Fin (j+3))) (σ : Set (TotalModuli ref.referencePeripheral Z))
    (hCompact : IsCompact σ) (hσ : MeasurableSet σ)
    (d L t : ℝ) (hd : 0 < d) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    ∃ D : ℝ, 0 ≤ D ∧ FrickeScreenRetainedBound ref.referencePeripheral Z σ (j+2) d L t D ∧
      (∫⁻ Γ, (intrinsicRootFrickeWaistCount ref.referencePeripheral Z σ (j+2) d L t
          (2*D+L) Γ : ℝ≥0∞) ∂η) ≤
        ENNReal.ofReal (localFiniteCapArea j * ∫ x in 0..L, localCapWaistDensity P G lam j x) := by
  obtain ⟨D,hD,hBound⟩ := compact_actual_fricke_screen_retained_bound ref Z σ hCompact (j+2) d L t hd ht
  obtain ⟨r,N,_,_,hBall,hMean⟩ := actual_intrinsic_fricke_screen_ball_mean_le
    T MI W0 S C η gs ns hs hpos hg lam hlam hdens hAnnealed j ref Z σ hσ d L t D hL ht hD hBound
  exact ⟨D,hD,hBound,by simpa only [hBall] using hMean⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
