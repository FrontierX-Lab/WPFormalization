import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.RootMeanLimit
import Papers.WP.Proof.Local.ConformalWitness.BadCapAnchor.FromRootMean

/-! The actual source-core implication for (X.3) and its connection to
(X.4). The open joint Borel geometry stays visible in the statement. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology UpperHalfPlane
universe v w z i

namespace WP.V5.Local.ConformalWitness.BadCapMultiplicity

open WP.External WP.External.HyperbolicPacking WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.Factorial WP.V5.Local.ParabolicMean WP.V5.MeasuredGeometry
open WP.V5.Local.TupleIntegral WP.V5.Local.ConformalWitness.BadCapAnchor

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G}
    {A : AmbientRealization H} {hcomplete : CompleteAmbient A}

/-- Visible geometric data name precisely the same actual truncated cores,
their waist indices and their count on the original measured source balls. -/
theorem actual_fixed_screen_mean_le_of_source_cores (B : SourceBundle A hcomplete)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) [IsFiniteMeasure η]
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (j : ℕ) (R : ℝ) (hR : 0 ≤ R) (r : ℝ≥0)
    (N : CompactGHP → ℕ) (hN : Measurable N) (K : ℕ) (hK : ∀ q, N q ≤ K)
    (hTV : Tendsto (fun m => totalVariationDistance
      (wpBallLaw B C (gs m) (ns m) (hs m) r) (η.map (fun Γ => quotientBall C Γ r)))
      atTop (𝓝 0))
    (hGeom : ∀ᶠ m in atTop,
      ∃ (ι : G.Moduli (gs m) (ns m) (fun _ => 0) → Type i)
        (Core : ∀ X, ι X → Set (OrbitSurface (B.group (gs m) (ns m) (hs m) X))),
        (∀ X c, MeasurableSet (Core X c)) ∧
        (∀ X c, area (B.group (gs m) (ns m) (hs m) X) (Core X c) ≤
          ENNReal.ofReal (localFiniteCapArea j)) ∧
        (∀ X, Nonempty (ι X ↪ ↥(H.shortPlanar X (j + 2) R))) ∧
        (∀ X (q : OrbitSurface (B.group (gs m) (ns m) (hs m) X)),
          (N (quotientBallAt C (B.group (gs m) (ns m) (hs m) X) q r) : ℝ≥0∞) =
            ∑' c, (Core X c).indicator (fun _ => (1 : ℝ≥0∞)) q)) :
    (∫⁻ Γ, (N (quotientBall C Γ r) : ℝ≥0∞) ∂η) ≤
      ENNReal.ofReal (localFiniteCapArea j * ∫ L in 0..R, localCapWaistDensity P G lam j L) := by
  apply actual_fixed_screen_mean_le_of_ball_tv B T MI C η gs ns hs hg lam hlam hd j R hR r N hN K hK hTV
  filter_upwards [hGeom, hg.eventually_ge_atTop 2] with m hm hgm
  obtain ⟨ι, Core, hCore, hArea, hWaist, hCount⟩ := hm
  exact actual_wp_ball_screen_mean_le B T MI C (gs m) (ns m) j (hs m) hgm R r N hN ι
    Core hCore hArea (fun X => Classical.choice (hWaist X)) hCount

/-- Countable bounded-screen exhaustion supplies the finite mean needed
by (X.4) for the same cap family and every positive-area core. -/
theorem actual_bad_cap_anchor_of_screen_exhaustion
    (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{0,v} P)
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) (hη : IsSurfaceIRS η)
    (lam : ℝ) (hlam : 0 < lam) (h : ℝ) (hh : 0 < h)
    (hH : h ≤ capSubcriticalExponent lam / (4 * Real.pi))
    (Caps : ∀ Γ : SurfaceGroup, Set (Set (OrbitSurface Γ)))
    (hFiniteArea : ∀ Γ A, A ∈ Caps Γ → area Γ A ≠ ⊤)
    (hCov : ∀ Γ Δ : SurfaceGroup,
      let := metricSpaceFromSpecification Γ (C.geometry Γ)
      let := metricSpaceFromSpecification Δ (C.geometry Δ)
      ∀ e : OrbitSurface Γ ≃ᵢ OrbitSurface Δ, MeasurePreserving e (area Γ) (area Δ) →
        ∀ q : OrbitSurface Γ, ({A ∈ Caps Δ | e q ∈ A}).Infinite ↔ ({A ∈ Caps Γ | q ∈ A}).Infinite)
    (hB : MeasurableSet {p : SurfaceGroup × ℍ | {A ∈ Caps p.1 | projection p.1 p.2 ∈ A}.Infinite})
    (r : ℕ → ℕ → ℝ≥0) (N : ℕ → ℕ → CompactGHP → ℕ)
    (hN : ∀ j i, Measurable (N j i))
    (hMono : ∀ Γ j, Monotone (fun i => (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞)))
    (hExhaust : ∀ Γ, capMultiplicity Γ (Caps Γ) (root Γ) =
      ∑' j, ⨆ i, (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞))
    (hMean : ∀ j i, (∫⁻ Γ, (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞) ∂η) ≤
      ENNReal.ofReal (localFiniteCapArea j *
        ∫ L in 0..(h * localFiniteCapArea j), localCapWaistDensity P G lam j L)) :
    ∀ᵐ Γ ∂η, ∀ Y : Set (OrbitSurface Γ), area Γ Y ≠ 0 →
      let F := {K ∈ Caps Γ | Y ⊆ K}
      F.Finite ∧ sSup ((area Γ) '' F) < ⊤ := by
  have hMeas : Measurable (fun Γ => capMultiplicity Γ (Caps Γ) (root Γ)) := by
    simp_rw [hExhaust]
    apply Measurable.tsum
    intro j
    apply Measurable.iSup
    intro i
    exact ((measurable_of_countable fun n : ℕ => (n : ℝ≥0∞)).comp (hN j i)).comp
      (measurable_quotientBall C (r j i))
  have hFinite := (actual_bad_cap_root_mean_le_of_screen_exhaustion P G C η lam hlam h hh hH
    Caps r N hN hMono hExhaust hMean).2.ne
  exact actual_bad_cap_anchor_of_finite_root_mean C η hη Caps hFiniteArea hCov hB hMeas hFinite

end WP.V5.Local.ConformalWitness.BadCapMultiplicity
