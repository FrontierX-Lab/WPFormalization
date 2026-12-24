import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeBadGeodesicCaps
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility
import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.PointedScreenAnchor

/-! The same bad geodesic cap is a single physical subset in the coherent
SL quotient and in the original PSL carrier of the WP local law. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
universe v
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Stage1
open WP.V5.Task2.CriticalMoving.Joint

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))

local instance badCapAnchorDeckFree : IsCancelSMul (Deck Γ) ℍ :=
  CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
local instance badCapAnchorLiftDiscrete : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
local instance badCapAnchorLiftFree : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l

local notation "Q" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "A" => WP.Geometry.HyperbolicModel.OrbitSurface.area l.group
local notation "e" => liftHomeomorph Γ l

/-- The exact bad-cap sets for the original PSL rooted law. -/
def nativePSLBadGeodesicCaps (h : ℝ) : Set (Set (OrbitSurface Γ)) :=
  (fun C => e '' C) '' nativeBadGeodesicCaps l.group h

private theorem same_native_area_image (hΓ : QuotientGeometrySpecification Γ) (D : Set Q) :
    area Γ (e '' D) = A D := by
  let E := liftHomeomorph Γ l
  have hMP := liftForward_measurePreserving Γ l hΓ
  have hEmb : MeasurableEmbedding (liftForward Γ l) :=
    E.toMeasurableEquiv.measurableEmbedding
  change area Γ (liftForward Γ l '' D) = A D
  rw [← hMP.map_eq, hEmb.map_apply, (liftForward_bijective Γ l).injective.preimage_image]

/-- The transported native catalogue contains only actual finite-area caps. -/
theorem nativePSLBadGeodesicCaps_finite_area (hΓ : QuotientGeometrySpecification Γ)
    (h : ℝ) (C : Set (OrbitSurface Γ)) (hC : C ∈ nativePSLBadGeodesicCaps Γ l h) :
    area Γ C ≠ ⊤ := by
  obtain ⟨D,hD,rfl⟩ := hC
  rw [same_native_area_image Γ l hΓ D]
  exact hD.1

/-- The original positive area and anchored cap area bound in (X.4)
are preserved on the same ambient quotient for the (X.6) construction. -/
theorem native_bad_geodesic_cap_anchor_of_PSL
    (hΓ : QuotientGeometrySpecification Γ) (h : ℝ)
    (hAnchor : ∀ E : Set (OrbitSurface Γ), area Γ E ≠ 0 →
      sSup (area Γ '' {C ∈ nativePSLBadGeodesicCaps Γ l h | E ⊆ C}) < ⊤) :
    ∀ Y : Set Q, A Y ≠ 0 →
      sSup (A '' {C ∈ nativeBadGeodesicCaps l.group h | Y ⊆ C}) < ⊤ := by
  let ha := same_native_area_image Γ l hΓ
  intro Y hY
  have hY' : area Γ (e '' Y) ≠ 0 := by rwa [ha Y]
  refine lt_of_le_of_lt (sSup_le_sSup ?_) (hAnchor (e '' Y) hY')
  rintro v ⟨C,⟨hC,hYC⟩,rfl⟩
  exact ⟨e '' C,⟨⟨C,hC,rfl⟩,image_mono hYC⟩,ha C⟩

open WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.V5.Local.Statements WP.V5.Local.TupleIntegral WP.V5.MeasuredGeometry

/-- The (X.4) anchor on the coherent lift of the original WP limit, from
almost-sure domination of native cap multiplicities by the screen count. -/
theorem actual_native_bad_cap_anchor_of_ae_pointed_screen_bound
    (P : WP.PsiTheory) (G : WP.External.WeilPeterssonGeometry.{0,v} P)
    (C : QuotientClassicalGeometry)
    (η : Measure SurfaceGroup) (hη : IsSurfaceIRS η)
    (lifts : ∀ Γ : SurfaceGroup, SL2Lift (Deck Γ))
    (lam : ℝ) (hlam : 0 < lam) (h : ℝ) (hh : 0 < h)
    (hH : h ≤ capSubcriticalExponent lam / (4 * Real.pi))
    (r : ℕ → ℕ → ℝ≥0) (N : ℕ → ℕ → WP.V5.MeasuredGeometry.CompactGHP → ℕ)
    (hN : ∀ j i, Measurable (N j i))
    (hMono : ∀ᵐ Γ ∂η, ∀ j, Monotone (fun i =>
      (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞)))
    (hBound : ∀ᵐ Γ ∂η, ∀ q,
      WP.V5.Local.ConformalWitness.BadCapAnchor.capMultiplicity Γ
          (nativePSLBadGeodesicCaps Γ (lifts Γ) h) q ≤
        ∑' j, ⨆ i, (N j i (quotientBallAt C Γ q (r j i)) : ℝ≥0∞))
    (hMean : ∀ j i, (∫⁻ Γ, (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞) ∂η) ≤
      ENNReal.ofReal (localFiniteCapArea j *
        ∫ L in 0..(h * localFiniteCapArea j), localCapWaistDensity P G lam j L)) :
    ∀ᵐ Γ ∂η, ∀ Y : Set (WP.Geometry.HyperbolicModel.OrbitSurface (lifts Γ).group),
      let μ := WP.Geometry.HyperbolicModel.OrbitSurface.area (lifts Γ).group
      μ Y ≠ 0 → sSup (μ '' {E ∈ nativeBadGeodesicCaps (lifts Γ).group h | Y ⊆ E}) < ⊤ := by
  have hSource := actual_bad_cap_anchor_of_ae_pointed_screen_bound P G C η hη lam hlam h hh hH
    (fun Γ => nativePSLBadGeodesicCaps Γ (lifts Γ) h)
    (fun Γ => nativePSLBadGeodesicCaps_finite_area Γ (lifts Γ) (C.geometry Γ) h)
    r N hN hMono hBound hMean
  filter_upwards [hSource] with Γ hΓ
  exact native_bad_geodesic_cap_anchor_of_PSL Γ (lifts Γ) (C.geometry Γ) h
    (fun E hE => (hΓ E hE).2)

/-- Transfer the WP (X.4) estimate for the exact screened bad-cap sets to
the same actual coherent quotient as the (X.6) boundary construction. -/
theorem actual_native_bad_cap_anchor_of_pointed_screen_exhaustion
    (P : WP.PsiTheory) (G : WP.External.WeilPeterssonGeometry.{0,v} P)
    (C : QuotientClassicalGeometry)
    (η : Measure SurfaceGroup) (hη : IsSurfaceIRS η)
    (lifts : ∀ Γ : SurfaceGroup, SL2Lift (Deck Γ))
    (lam : ℝ) (hlam : 0 < lam) (h : ℝ) (hh : 0 < h)
    (hH : h ≤ capSubcriticalExponent lam / (4 * Real.pi))
    (r : ℕ → ℕ → ℝ≥0) (N : ℕ → ℕ → WP.V5.MeasuredGeometry.CompactGHP → ℕ)
    (hN : ∀ j i, Measurable (N j i))
    (hMono : ∀ Γ q j, Monotone (fun i =>
      (N j i (quotientBallAt C Γ q (r j i)) : ℝ≥0∞)))
    (hExhaust : ∀ Γ q,
      WP.V5.Local.ConformalWitness.BadCapAnchor.capMultiplicity Γ
          (nativePSLBadGeodesicCaps Γ (lifts Γ) h) q =
        ∑' j, ⨆ i, (N j i (quotientBallAt C Γ q (r j i)) : ℝ≥0∞))
    (hMean : ∀ j i, (∫⁻ Γ, (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞) ∂η) ≤
      ENNReal.ofReal (localFiniteCapArea j *
        ∫ L in 0..(h * localFiniteCapArea j), localCapWaistDensity P G lam j L)) :
    ∀ᵐ Γ ∂η, ∀ Y : Set (WP.Geometry.HyperbolicModel.OrbitSurface (lifts Γ).group),
      let μ := WP.Geometry.HyperbolicModel.OrbitSurface.area (lifts Γ).group
      μ Y ≠ 0 → sSup (μ '' {E ∈ nativeBadGeodesicCaps (lifts Γ).group h | Y ⊆ E}) < ⊤ := by
  exact actual_native_bad_cap_anchor_of_ae_pointed_screen_bound P G C η hη lifts lam hlam h hh hH
    r N hN (Filter.Eventually.of_forall (fun Γ => hMono Γ (root Γ)))
    (Filter.Eventually.of_forall (fun Γ q => (hExhaust Γ q).le)) hMean

end WP.V5.Local.ConformalWitness.AnchoredHull
