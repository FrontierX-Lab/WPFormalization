import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.PointedScreenAnchor

/-! The original WP screen expectations supply the X.4 anchor after the
actual physical screen carriers and pointwise exhaustion are recognized. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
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

/-- The same physical cap screens give both the WP expectation estimate
and the simultaneous IRS anchor. The Borel screen realization and exact
all-point multiplicity exhaustion remain explicit. -/
theorem actual_bad_cap_anchor_of_pointed_source_cores (B : SourceBundle A hcomplete)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) (hη : IsSurfaceIRS η)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (h : ℝ) (hh : 0 < h) (hH : h ≤ capSubcriticalExponent lam / (4 * Real.pi))
    (Caps : ∀ Γ : SurfaceGroup, Set (Set (OrbitSurface Γ)))
    (hFiniteArea : ∀ Γ A, A ∈ Caps Γ → area Γ A ≠ ⊤)
    (r : ℕ → ℕ → ℝ≥0) (N : ℕ → ℕ → CompactGHP → ℕ)
    (hN : ∀ j i, Measurable (N j i)) (K : ℕ → ℕ → ℕ) (hK : ∀ j i q, N j i q ≤ K j i)
    (hMono : ∀ Γ q j, Monotone (fun i => (N j i (quotientBallAt C Γ q (r j i)) : ℝ≥0∞)))
    (hExhaust : ∀ Γ q, capMultiplicity Γ (Caps Γ) q =
      ∑' j, ⨆ i, (N j i (quotientBallAt C Γ q (r j i)) : ℝ≥0∞))
    (hTV : ∀ j i, Tendsto (fun m => totalVariationDistance
      (wpBallLaw B C (gs m) (ns m) (hs m) (r j i)) (η.map (fun Γ => quotientBall C Γ (r j i))))
      atTop (𝓝 0))
    (hGeom : ∀ j i, ∀ᶠ m in atTop,
      ∃ (ι : G.Moduli (gs m) (ns m) (fun _ => 0) → Type i)
        (Core : ∀ X, ι X → Set (OrbitSurface (B.group (gs m) (ns m) (hs m) X))),
        (∀ X c, MeasurableSet (Core X c)) ∧
        (∀ X c, area (B.group (gs m) (ns m) (hs m) X) (Core X c) ≤
          ENNReal.ofReal (localFiniteCapArea j)) ∧
        (∀ X, Nonempty (ι X ↪ ↥(H.shortPlanar X (j + 2) (h * localFiniteCapArea j)))) ∧
        (∀ X (q : OrbitSurface (B.group (gs m) (ns m) (hs m) X)),
          (N j i (quotientBallAt C (B.group (gs m) (ns m) (hs m) X) q (r j i)) : ℝ≥0∞) =
            ∑' c, (Core X c).indicator (fun _ => (1 : ℝ≥0∞)) q)) :
    ∀ᵐ Γ ∂η, ∀ Y : Set (OrbitSurface Γ), area Γ Y ≠ 0 →
      let F := {K ∈ Caps Γ | Y ⊆ K}
      F.Finite ∧ sSup ((area Γ) '' F) < ⊤ := by
  let : IsProbabilityMeasure η := hη.1
  refine actual_bad_cap_anchor_of_pointed_screen_exhaustion P G C η hη lam hlam h hh hH
    Caps hFiniteArea r N hN hMono hExhaust ?_
  intro j i
  have hR : 0 ≤ h * localFiniteCapArea j := by
    unfold localFiniteCapArea
    positivity
  exact actual_fixed_screen_mean_le_of_source_cores B T MI C η gs ns hs hg lam hlam hd
    j _ hR (r j i) (N j i) (hN j i) (K j i) (hK j i) (hTV j i) (hGeom j i)

end WP.V5.Local.ConformalWitness.BadCapMultiplicity
