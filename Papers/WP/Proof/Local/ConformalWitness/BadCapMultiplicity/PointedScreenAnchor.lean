import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.AnchorAssembly
import Papers.WP.Proof.Local.ConformalWitness.BadCapAnchor.ReRootBorel
import Papers.WP.Proof.Geometry.ProperMeasuredZero.Restrictions

/-! The known screen at arbitrary physical points automatically supplies
covariance and the jointly measurable infinite-count event for (X.4). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane
universe v

namespace WP.V5.Local.ConformalWitness.BadCapMultiplicity

open WP.External WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.TupleIntegral WP.V5.MeasuredGeometry WP.V5.Local.ConformalWitness.BadCapAnchor

private theorem actual_pointed_screen_ball_congr (C : QuotientClassicalGeometry)
    (Γ Δ : SurfaceGroup) :
    let := metricSpaceFromSpecification Γ (C.geometry Γ)
    let := metricSpaceFromSpecification Δ (C.geometry Δ)
    ∀ e : OrbitSurface Γ ≃ᵢ OrbitSurface Δ, MeasurePreserving e (area Γ) (area Δ) →
      ∀ q r, quotientBallAt C Γ q r = quotientBallAt C Δ (e q) r := by
  intros _ _ e he q r
  have hm : RootedMeasuredIsometry
      (quotientPointedAt C Γ q).toPointedMeasured
      (quotientPointedAt C Δ (e q)).toPointedMeasured := ⟨e, rfl, he.map_eq⟩
  exact Quot.sound (r := fun X Y : CompactPointedMeasured =>
    RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) (ProperZero.measured_closedBall hm r)

/-- The (X.4) simultaneous anchor on the limiting law. A screen bound at
almost every physical point of almost every surface suffices. Mass transport
uses the Borel screen event on the whole space of groups. -/
theorem actual_bad_cap_anchor_of_ae_physical_point_screen_bound
    (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{0,v} P)
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) (hη : IsSurfaceIRS η)
    (lam : ℝ) (hlam : 0 < lam) (h : ℝ) (hh : 0 < h)
    (hH : h ≤ capSubcriticalExponent lam / (4 * Real.pi))
    (Caps : ∀ Γ : SurfaceGroup, Set (Set (OrbitSurface Γ)))
    (hFiniteArea : ∀ Γ A, A ∈ Caps Γ → area Γ A ≠ ⊤)
    (r : ℕ → ℕ → ℝ≥0) (N : ℕ → ℕ → CompactGHP → ℕ)
    (hN : ∀ j i, Measurable (N j i))
    (hMono : ∀ᵐ Γ ∂η, ∀ j, Monotone (fun i =>
      (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞)))
    (hBound : ∀ᵐ Γ ∂η, ∀ᵐ q ∂area Γ, capMultiplicity Γ (Caps Γ) q ≤
      ∑' j, ⨆ i, (N j i (quotientBallAt C Γ q (r j i)) : ℝ≥0∞))
    (hMean : ∀ j i, (∫⁻ Γ, (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞) ∂η) ≤
      ENNReal.ofReal (localFiniteCapArea j *
        ∫ L in 0..(h * localFiniteCapArea j), localCapWaistDensity P G lam j L)) :
    ∀ᵐ Γ ∂η, ∀ Y : Set (OrbitSurface Γ), area Γ Y ≠ 0 →
      let F := {K ∈ Caps Γ | Y ⊆ K}
      F.Finite ∧ sSup ((area Γ) '' F) < ⊤ := by
  let S (Γ : SurfaceGroup) (q : OrbitSurface Γ) : ℝ≥0∞ :=
    ∑' j, ⨆ i, (N j i (quotientBallAt C Γ q (r j i)) : ℝ≥0∞)
  let Z (Γ : SurfaceGroup) := {q | S Γ q = ⊤}
  have hCov : ∀ Γ Δ : SurfaceGroup,
      let := metricSpaceFromSpecification Γ (C.geometry Γ)
      let := metricSpaceFromSpecification Δ (C.geometry Δ)
      ∀ e : OrbitSurface Γ ≃ᵢ OrbitSurface Δ, MeasurePreserving e (area Γ) (area Δ) →
        ∀ q : OrbitSurface Γ, e q ∈ Z Δ ↔ q ∈ Z Γ := by
    intros Γ Δ _ _ e he q
    change (S Δ (e q) = ⊤) ↔ (S Γ q = ⊤)
    simp only [S, ← actual_pointed_screen_ball_congr C Γ Δ e he q]
  have hMeas : Measurable (fun Γ => S Γ (root Γ)) := by
    apply Measurable.tsum
    intro j
    apply Measurable.iSup
    intro i
    exact ((measurable_of_countable fun n : ℕ => (n : ℝ≥0∞)).comp (hN j i)).comp
      (measurable_quotientBall C (r j i))
  have hB := measurableSet_pointed_pullback_of_root C Z hCov
    (measurableSet_eq_fun hMeas measurable_const)
  have hRoot : ∀ᵐ Γ ∂η, root Γ ∉ Z Γ :=
    (ae_lt_top hMeas (actual_bad_cap_screen_root_mean_le P G C η lam hlam h hh hH
      r N hN hMono hMean).2.ne).mono (fun _ hΓ => hΓ.ne)
  filter_upwards [actual_irs_equivariant_set_area_zero_of_root_null C η hη Z hCov hB hRoot,
    hBound] with Γ hNull hΓ
  have hNotTop : ∀ᵐ q ∂area Γ, S Γ q ≠ ⊤ := by
    apply (ae_iff).mpr
    simpa only [ne_eq, not_not, Z] using hNull
  have hCount : ∀ᵐ q ∂area Γ, ¬ {A ∈ Caps Γ | q ∈ A}.Infinite := by
    filter_upwards [hNotTop, hΓ] with q hq hDom hInf
    have hTop := (capMultiplicity_eq_top_iff Γ (Caps Γ) q).mpr hInf
    exact hq (top_unique (hTop ▸ hDom))
  have hNullCount : area Γ {q | {A ∈ Caps Γ | q ∈ A}.Infinite} = 0 := by
    simpa only [not_not] using (ae_iff.mp hCount)
  exact fun Y hY => actual_finite_area_cap_anchor Γ (Caps Γ) (hFiniteArea Γ) hNullCount Y hY

/-- The (X.4) simultaneous anchor on the limiting law. A screen bound at
every physical point of almost every surface suffices. Mass transport
uses the Borel screen event on the whole space of groups. -/
theorem actual_bad_cap_anchor_of_ae_pointed_screen_bound
    (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{0,v} P)
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) (hη : IsSurfaceIRS η)
    (lam : ℝ) (hlam : 0 < lam) (h : ℝ) (hh : 0 < h)
    (hH : h ≤ capSubcriticalExponent lam / (4 * Real.pi))
    (Caps : ∀ Γ : SurfaceGroup, Set (Set (OrbitSurface Γ)))
    (hFiniteArea : ∀ Γ A, A ∈ Caps Γ → area Γ A ≠ ⊤)
    (r : ℕ → ℕ → ℝ≥0) (N : ℕ → ℕ → CompactGHP → ℕ)
    (hN : ∀ j i, Measurable (N j i))
    (hMono : ∀ᵐ Γ ∂η, ∀ j, Monotone (fun i =>
      (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞)))
    (hBound : ∀ᵐ Γ ∂η, ∀ q, capMultiplicity Γ (Caps Γ) q ≤
      ∑' j, ⨆ i, (N j i (quotientBallAt C Γ q (r j i)) : ℝ≥0∞))
    (hMean : ∀ j i, (∫⁻ Γ, (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞) ∂η) ≤
      ENNReal.ofReal (localFiniteCapArea j *
        ∫ L in 0..(h * localFiniteCapArea j), localCapWaistDensity P G lam j L)) :
    ∀ᵐ Γ ∂η, ∀ Y : Set (OrbitSurface Γ), area Γ Y ≠ 0 →
      let F := {K ∈ Caps Γ | Y ⊆ K}
      F.Finite ∧ sSup ((area Γ) '' F) < ⊤ := by
  exact actual_bad_cap_anchor_of_ae_physical_point_screen_bound P G C η hη lam hlam h hh hH
    Caps hFiniteArea r N hN hMono
    (hBound.mono (fun _ hΓ => Filter.Eventually.of_forall hΓ)) hMean

/-- The original (X.4) anchor after the actual (X.1) screen is recognized
at every point. No separate covariance or jointly Borel predicate is
an additional premise. -/
theorem actual_bad_cap_anchor_of_pointed_screen_exhaustion
    (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{0,v} P)
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) (hη : IsSurfaceIRS η)
    (lam : ℝ) (hlam : 0 < lam) (h : ℝ) (hh : 0 < h)
    (hH : h ≤ capSubcriticalExponent lam / (4 * Real.pi))
    (Caps : ∀ Γ : SurfaceGroup, Set (Set (OrbitSurface Γ)))
    (hFiniteArea : ∀ Γ A, A ∈ Caps Γ → area Γ A ≠ ⊤)
    (r : ℕ → ℕ → ℝ≥0) (N : ℕ → ℕ → CompactGHP → ℕ)
    (hN : ∀ j i, Measurable (N j i))
    (hMono : ∀ Γ q j, Monotone (fun i => (N j i (quotientBallAt C Γ q (r j i)) : ℝ≥0∞)))
    (hExhaust : ∀ Γ q, capMultiplicity Γ (Caps Γ) q =
      ∑' j, ⨆ i, (N j i (quotientBallAt C Γ q (r j i)) : ℝ≥0∞))
    (hMean : ∀ j i, (∫⁻ Γ, (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞) ∂η) ≤
      ENNReal.ofReal (localFiniteCapArea j *
        ∫ L in 0..(h * localFiniteCapArea j), localCapWaistDensity P G lam j L)) :
    ∀ᵐ Γ ∂η, ∀ Y : Set (OrbitSurface Γ), area Γ Y ≠ 0 →
      let F := {K ∈ Caps Γ | Y ⊆ K}
      F.Finite ∧ sSup ((area Γ) '' F) < ⊤ := by
  exact actual_bad_cap_anchor_of_ae_pointed_screen_bound P G C η hη lam hlam h hh hH
    Caps hFiniteArea r N hN (Filter.Eventually.of_forall (fun Γ => hMono Γ (root Γ)))
    (Filter.Eventually.of_forall (fun Γ q => (hExhaust Γ q).le)) hMean

end WP.V5.Local.ConformalWitness.BadCapMultiplicity
