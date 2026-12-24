import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginActualRootDelaunay
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalOpeningLemma
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.NativeDenseCollapseMain

/-! The proved original Voronoi stem supplies the old-root opening used
by the printed cusp-opening lemma and the dense spectral limit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology BigOperators Classical
universe u v w z

namespace WP.V5.CuspOpening

open WP.External WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.DenseGeometry WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift WP.V5.Local.CoreMarking WP.V5.Local.BasedCarrier
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.ReferenceCutModel

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}

/-- Lemma O.1 with the old-root ray supplied by the proved original atlas. -/
theorem original_wp_cusp_opening_from_native_atlas :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (B : SourceBundle A hc)
        (hs : WP.Stable 0 (N+2)) (W : ClassicalWPTypeSource B 0 (N+2) hs)
        (F : ClassicalFiniteGeometrySource) (D : ClassicalFiniteWPDictionary B N hs W F)
        (S : ClassicalBorderedTypeSource W) (L : ℝ) (hL : 0 < L)
        (BMZ : ClassicalPositiveBMZChart S hL),
      let openCusp := openActualWPCusp D BMZ.decode
      let p := cuspVolume G 0 (N+2)/wpVolume G 0 (N+2) (oneBoundaryLengths (N+2) L)
      Measurable openCusp ∧
      (∃ R : Measure (G.Moduli 0 (N+2) (oneBoundaryLengths (N+2) L)), IsProbabilityMeasure R ∧
        oneBoundaryWPProbability G (N+2) L =
          ENNReal.ofReal p • Measure.map openCusp (wpProbability G 0 (N+2)) +
            ENNReal.ofReal (1-p) • R) ∧
      0 ≤ 1-p ∧ 1-p ≤ C*L^2 ∧
      ∃ H_Q : G.Moduli 0 (N+2) (fun _ => 0) → ℝ, Measurable H_Q ∧
        (∀ h : ℝ, 2 ≤ h → wpProbability G 0 (N+2) {X | h < H_Q X} ≤ ENNReal.ofReal (C/h^2)) ∧
        ∀ᵐ X ∂wpProbability G 0 (N+2),
          ∃ ht : StrictAdmissible 0 (D.encode X).1.1 (D.encode X).1.2,
            let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
            let R := F.realize t
            let U := W.sourceCusps X
            let Γ := U.lift.group
            letI := U.discrete
            letI := U.free
            ∃ Q : SL(2,ℝ),
              (Deck (B.group 0 (N+2) hs X)).map (MulAut.conj (QuotientGroup.mk Q : PSL2)).toMonoidHom =
                holonomyGroup R.geometry.atlas ∧
              (QuotientGroup.mk Q : PSL2) * (U.peripheral.generator 0 : PSL2) *
                  (QuotientGroup.mk Q : PSL2)⁻¹ = (QuotientGroup.mk (openingMatrix 0) : PSL2) ∧
              ∃ ribs : Set ℍ,
                (if N = 1 then ribs = oldOpeningTriplyPuncturedRibs t.val R else
                  ∃ v ∈ oldOpeningRootVoronoiCorner t R,
                    oldOpeningRootVoronoiStem t R = {z : ℍ | z.re=v.re ∧ v.im≤z.im} ∧
                    ribs = oldOpeningLeftRibAt v ∪ oldOpeningRightRibAt v) ∧
                IsGreatest (UpperHalfPlane.im '' ribs) (H_Q X) ∧
                let ΓL := openingFoldSurfaceGroup R.geometry.atlas (openingStrength L) (openingStrength_pos hL).le
                let l := openingFoldCoherentLift R.geometry.atlas (openingStrength L) (openingStrength_pos hL).le
                letI := native_free_of_torsionFree _ ΓL.property.2
                letI := lift_discrete (Deck ΓL) l
                letI := lift_free (Deck ΓL) l
                ∃ q : PSL2, ∃ η : MarkedRepresentation W.referencePeripheral (oneBoundaryLengths (N+2) L),
                  S.toOriginal (oneBoundaryLengths (N+2) L) (oneBoundaryLengths_nonneg _ _ hL.le) (toModuli η) =
                    openCusp X ∧
                  (markedImage η).val.group = ΓL.val.group.map (MulAut.conj q).toMonoidHom ∧
                  ∀ (φ : OrbitSurface Γ → ℝ) (M : NNReal) (Y : ℝ),
                    max (H_Q X) 1 < Y → L*Y ≤ ε → LipschitzWith M φ →
                    (∀ q, φ q ∈ Icc (0:ℝ) 1) →
                    OrbitSurface.area Γ (Function.support φ) < ⊤ →
                    weakEnergy Γ (fun q => (φ q:ℂ)) < ⊤ →
                    (∀ y ≥ Y, ∀ (hy : 0 < y) (x : ℝ),
                      φ (OrbitSurface.projection Γ (Q⁻¹ • openingRailPoint x y hy)) = 1) →
                    let a := OrbitSurface.area Γ (Function.support φ)+ENNReal.ofReal (C*L)
                    let E := weakEnergy Γ (fun q => (φ q:ℂ))+ENNReal.ofReal (C*(M:ℝ)^2*L^2*Y)
                    a < ⊤ ∧ E < ⊤ ∧ HasLiftedOpeningH1Cutoff ΓL l a E := by
  exact original_wp_cusp_opening (A:=A) (hc:=hc) actual_old_opening_root_delaunay

end WP.V5.CuspOpening

namespace WP.V5.DenseCapCount
open WP.V5.AmbientSpectral WP.V5.Stage1.SupercriticalActualRates
open WP WP.External WP.External.HyperbolicPacking WP.Probability
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.PointPrefix WP.V5.DenseShifts WP.V5.DenseGeometry
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.CuspOpening WP.Geometry.HyperbolicThin WP.RandomGeometry WP.V5.GenuineChildCut
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry OpeningHead WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.V5.DenseScales WP.V5.EndpointWaists WP.V5.RawFibre
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.CuspRelative WP.V5.Stage1.FermiCollar.ClassicalTargets

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (T : MulticurveTopology.{u,v,w,z} G H)
  (W : ClassicalWPSource SB) (hG : SourceGraphCertificates W)
  (Slices : ClassicalBorderedSlices W)
  (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)
  (MI : MirzakhaniIntegration G H T) (C₀ : CollarGeometry G H T)

include Slices MI C₀ in
/-- The original Theorem 18.1 limits with their physical opening proved. -/
theorem original_theorem_18_1_from_native_root_atlas
    (hClassical : FinitePunctureNegativeFormBound W hG)
    (F : ClassicalFiniteGeometrySource)
    (D : ∀ (N : ℕ) (hs : WP.Stable 0 (N+2)),
      ClassicalFiniteWPDictionary SB N hs (W.typeData 0 (N+2) hs) F)
    (hChoquet₀ : ∀ (N : ℕ) (Q : Set FiniteTree), AnalyticSet Q →
      NullMeasurableSet Q (fixedSizeTreeMeasure 0 N))
    (hChoquet : ∀ (ι : Type) [Countable ι] (m : Measure (ι → ℝ)) (U : Set (ι → ℝ)),
      AnalyticSet U → NullMeasurableSet U m)
    (hMin : NormalMinimizingSegmentComparison) (hHess : SquaredDistanceHessianComparison)
    (hBow : BowditchClosedSurfaceTriangulation) (hArea : BiLipschitzFaceAreaComparison)
    (hHeat : ClassicalHyperbolicHeatTimeOne)
    (hBishop : ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      letI : MetricSpace X := X.metric
      IsConnected (univ : Set X) →
      ∀ K : ℝ, 0 < K → (∀ x : X, -K ≤ gaussianCurvature g.weight x) →
      ∀ (R : ℝ), 0 < R → ∀ x : X,
        X.measure (Metric.ball x R) ≤ ENNReal.ofReal (2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)))
    (hCap : ClosedPlanarBoundaryCapping) (hResistance : PlanarResistanceCountComparison)
    (BMZ : ∀ (N : ℕ) (hs : WP.Stable 0 (N+2)) {L : ℝ} (hL : 0 < L),
      ClassicalPositiveBMZChart (Slices.typeSource 0 (N+2) hs) hL)
    (n : ℕ → ℕ) (hw : CollapseWindow n) :
    (∀ (k : ℕ) (e : ℝ), 0 < e → Tendsto (fun g => wpProbability G g (n g)
      {X | e < |supercriticalScale P g (n g) * nativeDensePositiveQuarterRank W hG S R g (n g) k X|})
      atTop (𝓝 0)) ∧
    (∀ K : Set (PointMeasure ℝ≥0), IsCompact K → Tendsto (fun g => wpProbability G g (n g)
      {X | nativeSourceSpectrumPointAg W hG S R g (n g) X ∈ K}) atTop (𝓝 0)) := by
  exact original_theorem_18_1_native_dense_spectral_collapse T W hG Slices S R MI C₀
    hClassical F D hChoquet₀ hChoquet hMin hHess hBow hArea hHeat hBishop hCap hResistance
    actual_old_opening_root_delaunay BMZ n hw

end WP.V5.DenseCapCount
