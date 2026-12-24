import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedGenusPants.Whole
import Papers.WP.Proof.V5.ShortCurves.Proofs.BoundaryEstimate.ExactTypeAdapter
import Papers.WP.Proof.V5.ShortCurves.Proofs.CriticalGraph.ExactTypeAdapter
import Papers.WP.Proof.V5.ShortCurves.Proofs.CriticalRaw.ExactTypeAdapter
import Papers.WP.Proof.V5.ShortCurves.Proofs.CuspAllocation.ExactTypeAdapter
import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedPants.ExactTypeAdapter
import Papers.WP.Proof.V5.ShortCurves.Proofs.PantsScale.ExactTypeAdapter
import Papers.WP.Proof.V5.ShortCurves.Proofs.PlanarIdentity.ExactTypeAdapter
import Papers.WP.Proof.V5.ShortCurves.Proofs.PositiveGenus.ExactTypeAdapter
import Papers.WP.Proof.V5.ShortCurves.Definitions
import Papers.WP.Proof.V5.ShortCurves.Stage1.ExactTypeAdapter
import Papers.WP.Proof.Spectral.PantsConsequences
import Papers.WP.Proof.Statements.Boundary
import Papers.WP.Proof.Tight.SeparatingGamma
import Papers.WP.Proof.RandomGeometry.PrimitiveSeparatingVolumeSum
import Papers.WP.Proof.RandomGeometry.GeneralPlanarDensitySeries
import Papers.WP.Proof.Critical.CutUniformRegimeRate
import Papers.WP.Proof.Critical.CutCuspSeries

/-!
Faithful v5 statement initialization for the short-curve domain.

The actual WP/curve/topology families are the original public interfaces.
They are not replaced by freely chosen point processes or limiting-law fields.
Their common concrete realization is still a stage-two obligation. Definitions
below are explicit integrals, convergent-series expressions or real constants;
only theorem proofs are temporarily admitted in this Task2 proposal.
-/

noncomputable section
universe u v w z
namespace WP.V5.Task2.ShortCurves

open MeasureTheory Filter Set Asymptotics
open WP.External
open scoped Topology BigOperators Classical

/-- The new fixed physical-window part of v5 Proposition14.3.
The nonzero boundaries, original curve counts and normalized WP measures all
refer to the same public geometric family. No concentration assumption is an
argument. This statement does not assert a concrete realization of the family.
-/
theorem fixed_pants_concentration
    (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G)
    (T : MulticurveTopology.{u,v,w,z} G H)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (L : ℝ) (hL : 0 < L) (hcollar : L < 2 * Real.arsinh 1) :
    ∀ η : ℝ, 0 < η →
      Tendsto (fun g : ℕ => (wpProbability G g (n g)).real
        {X | η ≤ |(H.pantsCount X L : ℝ) /
          (WP.pantsScale g (n g) *
            pantsBoundaryMass (WP.densityY ((n g : ℝ) / g)) L) - 1|})
        atTop (𝓝 0) := by
  exact WP.V5.Stage1.FixedPants.fixed_pants_concentration_exactTypeAdapter P G H T C MI n hn L hL hcollar

/-- The complete v5 Proposition14.3, including the old shrinking-window branch
and the new fixed physical-window branch. The temporary admission belongs to
the theorem proof, not to any geometric or analytic definition.
-/
theorem pants_concentration
    (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G)
    (T : MulticurveTopology.{u,v,w,z} G H)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (S : SpectralGeometry H) (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop) :
    (∀ (L : ℕ → ℝ), (∀ᶠ g in atTop, 0 < L g) →
      Tendsto L atTop (𝓝 0) →
      Tendsto (fun g : ℕ => WP.pantsScale g (n g) * L g ^ 2) atTop atTop →
      (∀ η : ℝ, 0 < η →
        Tendsto (fun g : ℕ => (wpProbability G g (n g)).real
          {X | η ≤ |(H.pantsCount X (L g) : ℝ) /
            (WP.pantsScale g (n g) * L g ^ 2) - 1|}) atTop (𝓝 0)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun g : ℕ => (wpProbability G g (n g)).real
          {X | ∃ ℓ, S.positiveEigenvalue X
            (Nat.floor ((1 - ε) * (WP.pantsScale g (n g) * L g ^ 2)) - 1) = some ℓ ∧
            ℓ ≤ 6 * L g}) atTop (𝓝 1))) ∧
    (∀ L : ℝ, 0 < L → L < 2 * Real.arsinh 1 →
      ∀ η : ℝ, 0 < η →
        Tendsto (fun g : ℕ => (wpProbability G g (n g)).real
          {X | η ≤ |(H.pantsCount X L : ℝ) /
            (WP.pantsScale g (n g) *
              pantsBoundaryMass (WP.densityY ((n g : ℝ) / g)) L) - 1|})
          atTop (𝓝 0)) := by
  constructor
  · intro L hLp hL hscale
    exact WP.RandomGeometry.short_pants_concentration P G H T C MI S n hn L hLp hL hscale
  · intro L hL hcollar
    exact fixed_pants_concentration P G H T C MI n hn L hL hcollar

/-- The scalar lower bound used for growing-genus linear spectral counts.
The denominator is formed in the reals, preserving the signed Euler formula.
-/
theorem pants_intensity_per_complexity_lower (a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∃ g₀ : ℕ, ∀ g : ℕ, g₀ ≤ g →
      ∀ n : ℕ, (g : ℝ) ≤ a * n →
        c ≤ WP.pantsScale g n / (2 * (g : ℝ) + (n : ℝ) - 2) := by
  exact WP.V5.Stage1.ShortTight.pants_intensity_per_complexity_lower_exactTypeAdapter a ha

/-- Exact two-vertex and iterated Gamma-profile convolutions in AppendixH.
In the second clause, the public allocation enumerates all ordered positive
complexities with total N+Q; the source comparison is f(N+1).
-/
theorem gamma_profile_convolution :
    (∃ C : ℝ, 0 < C ∧ ∀ ℓ : ℕ, 2 ≤ ℓ →
      (∑ a ∈ Finset.Icc 1 (ℓ - 1),
        WP.TightSeparating.gammaWeight a * WP.TightSeparating.gammaWeight (ℓ - a)) ≤
        C * WP.TightSeparating.gammaWeight (ℓ - 1)) ∧
    (∀ Q : ℕ, 1 ≤ Q → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      WP.TightSeparating.gammaAllocation Q N ≤
        C * WP.TightSeparating.gammaWeight (N + 1)) := by
  exact WP.V5.Stage1.ShortTight.gamma_profile_convolution_exactTypeAdapter

/-- The small-z estimates and stable generating identity in EquationI.1.
The functions are explicit series. The asymptotic filter stays to the right of
zero; the identity is stated on the original nonnegative convergence interval.
-/
theorem cusp_allocation_series :
    (fun z : ℝ => unstableDiskCuspSeries z - z ^ 2 / 2) =O[𝓝[>] (0 : ℝ)]
      (fun z : ℝ => z ^ 3) ∧
    (fun z : ℝ => unstableAnnulusCuspSeries z - z) =O[𝓝[>] (0 : ℝ)]
      (fun z : ℝ => z ^ 2) ∧
    (∀ h : ℕ, 1 ≤ h → ∀ z ∈ Ico (0 : ℝ) 1,
      (∑' q : ℕ, Real.Gamma ((h : ℝ) + q) / (q.factorial : ℝ) * z ^ q) =
        Real.Gamma (h : ℝ) * (1 - z) ^ (-(h : ℤ))) := by
  exact WP.V5.Stage1.CuspAllocation.cusp_allocation_series_exactTypeAdapter

/-- Hide--Thomas Section 5, Equation (5.1), in the original quantifier order.
The same actual WP/curve/cut family is coupled by ordinary integration,
collar and forgetting/gluing coherence. This explicitly corrects the earlier
weak initialization; the original all-fixed-genus/common-c conclusion is
unchanged. The count and variance proof is formal, conditional only on the
registered independent Manin--Zograf and HT bounded-boundary volume inputs.
The common concrete family realization remains a stage-two obligation. -/
theorem ht_fixed_genus_pants
    {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    (RG : MulticurveRestrictionGeometry G H T)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (L : ℝ) (hL : 0 < L) (hcollar : L < 2 * Real.arsinh 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : ℕ,
      Tendsto (fun n : ℕ => (wpProbability G g n).real
        {X | c * n ≤ (planarCuspCount T X 2 L : ℝ)}) atTop (𝓝 1) := by
  exact WP.V5.Stage1.HTMoments.faithful_ht_fixed_genus_pants P G H T RG C MI L hL hcollar

/-- The genus-zero identity behind the planar type intensity and endpoint
summability. The analytic identities are stated inside the original disk;
the endpoint assertion is convergence of the nonnegative coefficient sum. -/
theorem planar_genus_zero_identity (P : WP.PsiTheory) :
    (∀ x ∈ Ico (0 : ℝ) WP.xCritical,
      ((iteratedDeriv 2 (WP.Phi P 0)) (x : ℂ)).re = WP.inverseY x ∧
      WP.markedF P 0 1 x = ∫ y : ℝ in (0)..x, WP.inverseY y) ∧
    Summable (fun k : ℕ => WP.RandomGeometry.generalPlanarTypeWeight P k WP.xCritical) := by
  exact WP.V5.Stage1.ShortPlanarIdentity.planar_genus_zero_identity_exactTypeAdapter P

/-- The uniform comparison and the two density endpoints stated after PS1.
All natural-number subtraction is confined to the existing exact q definition;
the comparison denominators use real sums. -/
theorem pants_scale_comparison_and_endpoints :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g n : ℕ, 1 ≤ g → 2 ≤ n →
      c * (n : ℝ)^2 / ((g : ℝ) + n) ≤ WP.pantsScale g n ∧
      WP.pantsScale g n ≤ C * (n : ℝ)^2 / ((g : ℝ) + n)) ∧
    (∀ n : ℕ → ℕ,
      Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop →
      Tendsto (fun g : ℕ => (n g : ℝ) / g) atTop (𝓝 0) →
      Tendsto (fun g : ℕ => WP.pantsScale g (n g) /
        ((n g : ℝ)^2 / (32 * Real.pi^2 * g))) atTop (𝓝 1)) ∧
    (∀ n : ℕ → ℕ,
      Tendsto (fun g : ℕ => (n g : ℝ) / g) atTop atTop →
      Tendsto (fun g : ℕ => WP.pantsScale g (n g) /
        (WP.xCritical * n g / (8 * Real.pi^2))) atTop (𝓝 1)) := by
  exact WP.V5.Stage1.ShortPantsScale.pants_scale_comparison_and_endpoints_exactTypeAdapter

/-- The exact positive factor and relative marked-parent bound in FS2.
The sum retains every positive child genus, including genus one. -/
theorem positive_genus_separating_series (P : WP.PsiTheory) :
    (∀ g : ℕ, 2 ≤ g → ∃ Q : ℂ → ℂ,
      (∀ z : ℂ, ‖z‖ < WP.xCritical → AnalyticAt ℂ Q z) ∧
      (∀ j : ℕ, 0 ≤ WP.realCoeff Q j ∧ (WP.coeff Q j).im = 0) ∧
      (∀ z : ℂ, ‖z‖ < WP.xCritical →
        WP.RandomGeometry.primitiveSeparatingSeries P g z =
          WP.universalV P z ^ (2 * g - 2) * Q z)) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g →
      ∀ Y ∈ Ico (0 : ℝ) WP.y₀,
        (WP.RandomGeometry.primitiveSeparatingSeries P g (WP.XR Y : ℂ)).re /
          WP.markedF P g 1 (WP.XR Y) ≤
          C * WP.a Y * WP.r Y ^ 2 / (g : ℝ)^2) := by
  exact WP.V5.Stage1.ShortPositiveGenus.positive_genus_separating_series_exactTypeAdapter P

/-- Mirzakhani's topology-uniform boundary estimate, including stable genus
zero. This is an external classical theorem statement about the same geometric
WP measure, rather than a new field of a volume or random-surface interface. -/
theorem classical_boundary_volume_estimate {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (g n : ℕ) (hs : WP.Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    1 ≤ wpVolume G g n L / cuspVolume G g n ∧
      wpVolume G g n L / cuspVolume G g n ≤ Real.exp ((∑ i, L i) / 2) := by
  exact WP.V5.Stage1.ShortBoundary.classical_boundary_volume_estimate_exactTypeAdapter G g n hs L hL

/-- The finite raw majorant before any positive-density critical limit.
The sum is over individually named cusp assignments. It equals the source
multinomial form with its n! and all q_i! factors after histogram reindexing.
The upper envelope allows n=0 and never assumes a positive limiting density. -/
theorem critical_cut_raw_majorant {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (k Q : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q)
    (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ,
      (n : ℝ) ≤ A * Real.sqrt g → ∀ S : WP.Critical.CutSkeleton k Q,
      ∀ s : Finset (WP.Critical.CutGraphOrbits.Orbits T S (g:=g) (n:=n)),
      ∀ B : WP.Critical.CutGraphOrbits.BoundedAllocation g n Q → Prop,
      (∀ o ∈ s, B (WP.Critical.CutGraphOrbits.boundedAllocation T S o)) →
      (∑ o ∈ s, ∫⁻ X, T.orbitSum o.val (WP.Critical.cutLengthTest k L) X
          ∂wpProbability G g n) ≤
        ENNReal.ofReal (C *
          (∑ a ∈ (WP.Critical.CutGraphOrbits.canonicalAllocations S g n).filter B,
            WP.Critical.CutGraphOrbits.allocationGamma S a) /
          Real.Gamma (WP.complexity g n)) := by
  exact WP.V5.Stage1.CriticalRaw.critical_cut_raw_majorant_exactTypeAdapter G T MI k Q hk hQ A L hA hL

/-- The explicit positive-series graph bound and its genus rate, with the
specified extra-cusp gain. The finite envelope includes zero-density sequences;
only this numerical envelope, not a positive-c critical limit, is reusable there. -/
theorem critical_graph_envelope {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (k Q u₀ v₀ w₀ : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hw : 1 ≤ w₀)
    (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ,
      (n : ℝ) ≤ A * Real.sqrt g → ∀ S : WP.Critical.CutSkeleton k Q,
      S.Connected →
      let h : ℝ := 2 * (g : ℝ) - 2 + n
      (∫⁻ X, WP.Critical.CutGraphOrbits.cutPartitionCount T S
          (g:=g) (n:=n) u₀ v₀ w₀ L X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C * h ^ ((u₀ : ℝ) - w₀ + 1) *
          unstableDiskCuspSeries (n / h) ^ u₀ * unstableAnnulusCuspSeries (n / h) ^ v₀) ∧
      (∫⁻ X, WP.Critical.CutGraphOrbits.cutPartitionCount T S
          (g:=g) (n:=n) u₀ v₀ w₀ L X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C * (g : ℝ) ^ (1 - (w₀ : ℝ) - (v₀ : ℝ) / 2)) ∧
      (∫⁻ X, WP.Critical.CutGraphOrbits.cutMarkedPartitionCount T S
          (g:=g) (n:=n) u₀ v₀ w₀ L X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C * (g : ℝ) ^ (1 - (w₀ : ℝ) - ((v₀ : ℝ) + 1) / 2)) := by
  exact WP.V5.Stage1.CriticalGraph.critical_graph_envelope_exactTypeAdapter G T MI k Q u₀ v₀ w₀ hk hQ hw A L hA hL

/-- Exact zero-density endpoint of the source tight length scale. -/
theorem tight_scale_zero : WP.tightScale 0 = 1 := by
  exact WP.V5.Stage1.ShortTight.tight_scale_zero_exactTypeAdapter

end WP.V5.Task2.ShortCurves
