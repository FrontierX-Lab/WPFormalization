import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OrbitalGreenBound
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OrbitalGreenConvergence
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FilledGreenObstruction

/-! The orbital identity for the original normalized Green field, and its
Poincaré series on the effective native PSL group in Corollary 20.3. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Filter Metric InnerProductSpace MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology BigOperators Manifold ContDiff

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.GeodesicFlow

/-- A normalized minimal Green field on the original quotient is exactly
the infinite sum of literal plane kernels, off its pole. -/
theorem actual_normalized_minimal_green_eq_orbital
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : ℍ) (L : OrbitSurface Γ → ℝ)
    (hL : ∀ q ≠ OrbitSurface.projection Γ o, 0 ≤ L q)
    (hLH : ∀ w : ℍ, OrbitSurface.projection Γ w ≠ OrbitSurface.projection Γ o →
      HarmonicAt (realComplexLift Γ L) (w : ℂ))
    (hNorm : ∃ C : ℝ, ∀ᶠ q in 𝓝[≠] (OrbitSurface.projection Γ o),
      |L q - actualGreenLogPole Γ (OrbitSurface.projection Γ o) q| ≤ C)
    (hMin : ∀ v : OrbitSurface Γ → ℝ, (∀ q ≠ OrbitSurface.projection Γ o, 0 ≤ v q) →
      (∀ w : ℍ, OrbitSurface.projection Γ w ≠ OrbitSurface.projection Γ o →
        HarmonicAt (realComplexLift Γ v) (w : ℂ)) →
      (∃ C : ℝ, ∀ᶠ q in 𝓝[≠] (OrbitSurface.projection Γ o),
        |v q - actualGreenLogPole Γ (OrbitSurface.projection Γ o) q| ≤ C) →
      ∀ q ≠ OrbitSurface.projection Γ o, L q ≤ v q)
    (z : ℍ) (hz : OrbitSurface.projection Γ z ≠ OrbitSurface.projection Γ o) :
    L (OrbitSurface.projection Γ z) = ∑' γ : Γ, planarGreenRadial (dist z (γ • o)) := by
  have hP := actual_poincare_summable_of_normalized_green Γ o z hz L hL hLH hNorm
  have hPair := (actual_poincareTerm_summable_pair_iff Γ z o).mpr hP
  obtain ⟨hOrb,hOrbH,hOrbNorm⟩ := actual_orbital_green_normalized Γ o z hPair
  have hLow := hMin (actualOrbitalGreen Γ o) hOrb hOrbH hOrbNorm _ hz
  rw [actualOrbitalGreen_projection] at hLow
  have hS := (actual_orbital_green_summable_iff_poincare Γ z o hz).mpr hP
  exact le_antisymm hLow (hS.tsum_le_of_sum_le
    (original_orbital_green_finite_sum_le_of_normalized_pole Γ o z hz L hL hLH hNorm))

/-- The precise analytic criterion on the same original complete quotient:
Poincaré summability is equivalent to existence of a nonnegative harmonic
kernel with the normalized logarithmic pole. -/
theorem actual_normalized_green_exists_iff_poincare
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o z : ℍ) (hz : OrbitSurface.projection Γ z ≠ OrbitSurface.projection Γ o) :
    (∃ L : OrbitSurface Γ → ℝ, (∀ q ≠ OrbitSurface.projection Γ o, 0 ≤ L q) ∧
      (∀ w : ℍ, OrbitSurface.projection Γ w ≠ OrbitSurface.projection Γ o →
        HarmonicAt (realComplexLift Γ L) (w : ℂ)) ∧
      (∃ C : ℝ, ∀ᶠ q in 𝓝[≠] (OrbitSurface.projection Γ o),
        |L q - actualGreenLogPole Γ (OrbitSurface.projection Γ o) q| ≤ C)) ↔
    Summable (fun γ : Γ => Real.exp (-dist z (γ • z))) := by
  constructor
  · rintro ⟨L,hL,hH,hNorm⟩
    exact actual_poincare_summable_of_normalized_green Γ o z hz L hL hH hNorm
  · intro hs
    exact ⟨actualOrbitalGreen Γ o,
      actual_orbital_green_normalized Γ o z ((actual_poincareTerm_summable_pair_iff Γ z o).mpr hs)⟩

/-- The argument of Appendix X yields the quotient Green identity directly
for the increasing original finite-domain kernels, including its exact
physical normalization. -/
theorem actual_green_exhaustion_limit_eq_orbital
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hArea : OrbitSurface.area Γ univ = ⊤) (o : ℍ)
    (U : ℕ → Set (OrbitSurface Γ)) (hU : ∀ n, IsOpen (U n))
    (hConn : ∀ n, IsConnected (U n)) (hCompact : ∀ n, IsCompact (closure (U n)))
    (ho : ∀ n, OrbitSurface.projection Γ o ∈ U n)
    (hUMono : Monotone U) (hCover : ⋃ n, U n = univ)
    (u : ℕ → OrbitSurface Γ → ℝ) (hMono : ∀ q, Monotone (fun n => u n q))
    (hExt : ∀ n q, q ∉ U n → u n q = 0)
    (hCont : ∀ n, ContinuousOn (u n) (closure (U n) \ {OrbitSurface.projection Γ o}))
    (hBoundary : ∀ n q, q ∈ frontier (U n) → u n q = 0)
    (hHarmonic : ∀ n (w : ℍ),
      OrbitSurface.projection Γ w ∈ U n \ {OrbitSurface.projection Γ o} →
      HarmonicAt (realComplexLift Γ (u n)) (w : ℂ))
    (hUnit : ∀ n, HasGreenUnitSource Γ (U n) (OrbitSurface.projection Γ o) (u n) (hHarmonic n))
    (hPos : ∀ n q, q ∈ U n \ {OrbitSurface.projection Γ o} → 0 ≤ u n q)
    (hNorm : ∀ n, ∃ A : ℝ, ∀ᶠ q in 𝓝[≠] (OrbitSurface.projection Γ o),
      |u n q - actualGreenLogPole Γ (OrbitSurface.projection Γ o) q| ≤ A)
    (V κ : ℝ) (hV : 0 < V) (hκ : 0 < κ)
    (hIso : ∀ D : Set (OrbitSurface Γ), IsOpen D → IsConnected D → IsCompact (closure D) →
      OrbitSurface.projection Γ o ∈ D → HasNativeSmoothBoundary Γ D →
      V ≤ (OrbitSurface.area Γ D).toReal →
      κ * (OrbitSurface.area Γ D).toReal ≤ (Measure.hausdorffMeasure 1 (frontier D)).toReal)
    (z : ℍ) (hz : OrbitSurface.projection Γ z ≠ OrbitSurface.projection Γ o) :
    (⨆ n, u n (OrbitSurface.projection Γ z)) =
      ∑' γ : Γ, planarGreenRadial (dist z (γ • o)) := by
  obtain ⟨hResult,⟨hLH,_⟩,hLNorm,hMin⟩ :=
    actual_normalized_minimal_green_of_anchored_bound Γ hArea (OrbitSurface.projection Γ o) U hU hConn
      hCompact ho hUMono hCover u hMono hExt hCont hBoundary hHarmonic hUnit hPos hNorm V κ hV hκ hIso
  exact actual_normalized_minimal_green_eq_orbital Γ o (fun q => ⨆ n, u n q)
    (fun q hq => (hResult q hq).2.le) hLH hLNorm hMin z hz

/-- Coherent lifting preserves the actual Poincaré series, with the same
base point and the effective PSL deck group from the local surface. -/
theorem actual_native_poincare_summable_iff_lift
    (Γ : WP.V5.Local.Representation.SurfaceGroup) (l : WP.V5.Local.SL2Lift (WP.V5.Local.Representation.Deck Γ)) (z : ℍ) :
    Summable (fun γ : WP.V5.Local.Representation.Deck Γ => Real.exp (-dist z ((γ : WP.V5.Local.PSL2) • z))) ↔
      Summable (fun γ : l.group => Real.exp (-dist z (γ • z))) := by
  have h := (l.equivalence.toEquiv.summable_iff (f :=
    fun γ : WP.V5.Local.Representation.Deck Γ => Real.exp (-dist z ((γ : WP.V5.Local.PSL2) • z)))).symm
  have hEq : ((fun γ : WP.V5.Local.Representation.Deck Γ => Real.exp (-dist z ((γ : WP.V5.Local.PSL2) • z))) ∘
      l.equivalence.toEquiv) = fun γ : l.group => Real.exp (-dist z (γ • z)) := by
    funext γ
    change Real.exp (-dist z ((l.equivalence γ : WP.V5.Local.PSL2) • z)) =
      Real.exp (-dist z ((γ : SL(2, ℝ)) • z))
    rw [WP.V5.Task2.CriticalMoving.Joint.lift_action Γ l γ z]
  rwa [hEq] at h

/-- The quotient Green orbital series itself is preserved by that native
effective projection of the deck group. -/
theorem actual_native_orbital_green_eq_lift
    (Γ : WP.V5.Local.Representation.SurfaceGroup) (l : WP.V5.Local.SL2Lift (WP.V5.Local.Representation.Deck Γ)) (o z : ℍ) :
    (∑' γ : WP.V5.Local.Representation.Deck Γ, planarGreenRadial (dist z ((γ : WP.V5.Local.PSL2) • o))) =
      ∑' γ : l.group, planarGreenRadial (dist z (γ • o)) := by
  have h := (l.equivalence.toEquiv.tsum_eq
    (fun γ : WP.V5.Local.Representation.Deck Γ => planarGreenRadial (dist z ((γ : WP.V5.Local.PSL2) • o)))).symm
  refine h.trans ?_
  apply tsum_congr
  intro γ
  change planarGreenRadial (dist z ((l.equivalence γ : WP.V5.Local.PSL2) • o)) =
    planarGreenRadial (dist z ((γ : SL(2, ℝ)) • o))
  rw [WP.V5.Task2.CriticalMoving.Joint.lift_action Γ l γ o]

/-- A planar conformal filling forces divergence of the actual original
Poincaré series. The cusp centers are the literal closed discrete added set. -/
theorem actual_poincare_diverges_of_filled_plane
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (z : ℍ) (hPlane : Nonempty
      (CuspDiskFamily.FilledPoint Γ ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ ℂ)) :
    ¬ Summable (fun γ : Γ => Real.exp (-dist z (γ • z))) := by
  intro hs
  obtain ⟨hNonneg,hH,hNorm⟩ := actual_orbital_green_normalized Γ z z hs
  have hPole := actual_green_field_tendsto_of_normalized_pole Γ (OrbitSurface.projection Γ z)
    (actualOrbitalGreen Γ z) hNorm
  exact actual_filled_not_biholomorphic_plane_of_green Γ (OrbitSurface.projection Γ z)
    (actualOrbitalGreen Γ z) hH hNonneg hPole hPlane

/-- The same divergence conclusion is on the effective native PSL deck
group, with exactly its recovered coherent action on the original filling. -/
theorem actual_native_poincare_diverges_of_filled_plane
    (Γ : WP.V5.Local.Representation.SurfaceGroup)
    (l : WP.V5.Local.SL2Lift (WP.V5.Local.Representation.Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] (z : ℍ)
    (hPlane : Nonempty (CuspDiskFamily.FilledPoint l.group ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ ℂ)) :
    ¬ Summable (fun γ : WP.V5.Local.Representation.Deck Γ =>
      Real.exp (-dist z ((γ : WP.V5.Local.PSL2) • z))) := by
  intro hs
  exact actual_poincare_diverges_of_filled_plane l.group z hPlane
    ((actual_native_poincare_summable_iff_lift Γ l z).mp hs)

end WP.V5.Local.ConformalWitness.AnchoredHull
