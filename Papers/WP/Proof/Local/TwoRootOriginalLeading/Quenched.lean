import Papers.WP.Proof.Local.TwoRootOriginalLeading.Signed
import Papers.WP.Proof.Local.TwoRootOriginalLeading.MixedLeadingLimit
import Papers.WP.Proof.Local.ActualJointPrintedFamily.Family
import Papers.WP.Proof.Local.AreaRootedBalls.SameSurfaceProduct
import Papers.WP.Proof.Local.Joint.NativeSourceBundle
import Papers.WP.Proof.Local.FrameHaar.Geometry

/-! Common actual WP sampling for the signed two-carrier limit and the
annealed and quenched laws of §20.1. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

universe v w z
open Set MeasureTheory Filter
open scoped Topology NNReal
namespace WP.V5.Stage1.OriginalLeadingPair

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.DoubleSurface WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.TupleIntegral WP.V5.Local.Factorial WP.V5.Local.BorderedWP
open WP.V5.Local.ParabolicMean WP.V5.Local.SpatialBall WP.V5.MeasuredGeometry
open WP.V5.RootLength WP.V5.RawFibre WP.V5.Stage1.NativeQuotient
open WP.V5.Stage1.PairSigned WP.V5.Local.AnnularVariance WP.V5.Local.FactorialConcentration

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{0,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)

section CommonLaw

variable (SB : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource SB)
  (MI : MirzakhaniIntegration G H T) (S : ClassicalBorderedSlices W0)

local notation "C₀" => quotientClassicalGeometry

include MI S in
/-- On the actual WP source, the factorial law with the printed W.4
functional also gives (20.1) and (20.2). The same F supplies the signed
two-carrier product limit. The measured balls of two independent area
roots on one WP surface converge on every bounded Borel product test to
the product of the two readings of this law. -/
theorem exists_actual_quenched_and_original_pair_limits :
    ∃ F : FibreFamily G,
      (∀ (g n : ℕ) (st : WP.Stable g n) (Ls : Fin n → ℝ) (hLs : ∀ i, 0 ≤ Ls i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral Ls),
        F g n st Ls hLs R hR j hj f
          ((S.typeSource g n st).toOriginal Ls hLs (toModuli rho)) =
            WP.V5.ActualSignedFibre.signedFibre
              (WP.V5.ActualCutFibres.representedCoreGroup
                (W0.typeData g n st).referencePeripheral Ls rho) R j (extendWindowTest f.val)) ∧
      ∃ η : {lam : ℝ // 0 < lam} → Measure SurfaceGroup,
      ∀ p : {lam : ℝ // 0 < lam},
        let L := unframedQuotientLaw C₀ (η p)
        IsSurfaceIRS (η p) ∧ AnnealedAt SB C₀ p.val L ∧
        IsUnimodularHyperbolicLaw C₀ L ∧ QuenchedAt SB C₀ p.val L ∧
        (∀ L' : Measure (HyperbolicClass C₀), AnnealedAt SB C₀ p.val L' → L' = L) ∧
        (∀ (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j),
          (∫ a, extendWindowTest f.val a ∂expectedFactorialMeasure
            ((η p).map (fun Gamma => primitiveConfigurationExact Gamma R)) j) =
              fullPrintedLimitFunctional F p.val R hR j hj f) ∧
        ∀ (gs ns : ℕ → ℕ) (hs : ∀ k, WP.Stable (gs k) (ns k)),
          Tendsto gs atTop atTop →
          Tendsto (fun k => cuspDensity (gs k) (ns k)) atTop (𝓝 p.val) →
          (∀ (r s : ℝ≥0) (f q : CompactGHP → ℝ), Measurable f → Measurable q →
            (∃ K : ℝ, ∀ b, |f b| ≤ K) → (∃ J : ℝ, ∀ b, |q b| ≤ J) →
            Tendsto (fun k => ∫ b, f b.1 * q b.2
                ∂wpSameSurfaceBallPairLaw SB C₀ (gs k) (ns k) (hs k) r s)
              atTop (𝓝 ((∫ x, f (hyperbolicBall C₀ x r) ∂L) *
                ∫ x, q (hyperbolicBall C₀ x s) ∂L))) ∧
          ∀ (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f q : BorelWindowTest R j),
            let μ k := wpProbability G (gs k) (ns k)
            let a k := physicalArea (gs k) (ns k)
            let α (e : BorelWindowTest R j) :=
              (∫ a, extendWindowTest e.val a ∂expectedFactorialMeasure
                ((η p).map (fun Gamma => primitiveConfigurationExact Gamma R)) j) -
              ((p.val/(2*Real.pi*(2+p.val))) *
                WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j e.val +
                WP.V5.Local.AnnularVariance.annularLimit (G := G) p.val R j e.val)
            (∀ e : BorelWindowTest R j, α e =
              (p.val/(2*Real.pi*(2+p.val))) * fullPrintedPlanarFormula F p.val R hR j hj e) ∧
            Tendsto (fun k => ∫ X,
              originalLeadingDisjointSignedSum W0 (hs k) R j f q X/(a k)^2 ∂μ k)
                atTop (𝓝 (α f*α q)) ∧
            Tendsto (fun k => ∫ X,
              originalSignedDisjointPairSum (SB := SB) A AC.complete_domain (hs k) R R j j
                (extendWindowTest f.val) (extendWindowTest q.val) X/(a k)^2 ∂μ k)
                atTop (𝓝 (α f*α q)) := by
  obtain ⟨F, hF, η, hη⟩ :=
    JointPrintedFamily.exists_same_actual_joint_full_printed_factorial_family A T AC SB W0 MI S C₀
  refine ⟨F, hF, η, fun p => ?_⟩
  obtain ⟨_, _, hIRS, _, hA, hMTP, hQ, _, _, hPrinted⟩ := hη p
  refine ⟨hIRS, hA, hMTP, hQ, ?_, hPrinted, fun gs ns hs hg hd => ⟨?_, ?_⟩⟩
  · intro L' hL'
    exact HyperbolicLaw.annealedAt_at_most_one SB C₀ p.val p.property.le
      L' (unframedQuotientLaw C₀ (η p)) hL' hA
  · have hpos (k : ℕ) : G.wpMeasure (gs k) (ns k) (fun _ => 0) univ ≠ 0 := by
      intro hk
      have hw := (source_wp_probability (G := G) (gs k) (ns k) (hs k)).measure_univ
      simp [wpProbability, hk] at hw
    intro r s f q hf hq hB hB'
    exact wp_same_surface_ball_pair_limit SB C₀ p.val (unframedQuotientLaw C₀ (η p))
      hA hQ gs ns hs hpos hg hd r s f q hf hq hB hB'
  · intro R hR j hj f q μ a α
    have hα (e : BorelWindowTest R j) : α e =
        (p.val/(2*Real.pi*(2+p.val))) * fullPrintedPlanarFormula F p.val R hR j hj e := by
      dsimp only [α]
      rw [hPrinted R hR j hj e, WP.V5.Local.AnnularVariance.annularLimit,
        WP.V5.PlanarLimit.annular_printed_density p.val R j e, fullPrintedLimitFunctional,
        add_sub_cancel_left]
    refine ⟨hα, ?_⟩
    rw [hα f, hα q]
    exact original_signed_leading_pair_factorization W0 S F hF T FrameHaar.fixedFrameHaarGeometry
      gs ns hs hg p.val p.property hd R hR j hj f q

include MI S in
/-- Keep the actual supporting pieces in the original quenched and two-root limits. -/
theorem exists_actual_quenched_and_original_pair_limits_with_support :
    ∃ (support : ∀ (g n : ℕ) (X : G.Moduli g n (fun _ => 0)),
        WP.External.ShortSupportingPieceGeometry.SupportingPieceClassics (A.model g n X)
          (AC.complete_domain g n X)) (F : FibreFamily G),
      (∀ (g n : ℕ) (st : WP.Stable g n) (Ls : Fin n → ℝ) (hLs : ∀ i, 0 ≤ Ls i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral Ls),
        F g n st Ls hLs R hR j hj f
          ((S.typeSource g n st).toOriginal Ls hLs (toModuli rho)) =
            WP.V5.ActualSignedFibre.signedFibre
              (WP.V5.ActualCutFibres.representedCoreGroup
                (W0.typeData g n st).referencePeripheral Ls rho) R j (extendWindowTest f.val)) ∧
      ∃ η : {lam : ℝ // 0 < lam} → Measure SurfaceGroup,
      ∀ p : {lam : ℝ // 0 < lam},
        let L := unframedQuotientLaw C₀ (η p)
        IsSurfaceIRS (η p) ∧ AnnealedAt SB C₀ p.val L ∧
        IsUnimodularHyperbolicLaw C₀ L ∧ QuenchedAt SB C₀ p.val L ∧
        (∀ L' : Measure (HyperbolicClass C₀), AnnealedAt SB C₀ p.val L' → L' = L) ∧
        (∀ (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j),
          (∫ a, extendWindowTest f.val a ∂expectedFactorialMeasure
            ((η p).map (fun Gamma => primitiveConfigurationExact Gamma R)) j) =
              fullPrintedLimitFunctional F p.val R hR j hj f) ∧
        ∀ (gs ns : ℕ → ℕ) (hs : ∀ k, WP.Stable (gs k) (ns k)),
          Tendsto gs atTop atTop →
          Tendsto (fun k => cuspDensity (gs k) (ns k)) atTop (𝓝 p.val) →
          (∀ (r s : ℝ≥0) (f q : CompactGHP → ℝ), Measurable f → Measurable q →
            (∃ K : ℝ, ∀ b, |f b| ≤ K) → (∃ J : ℝ, ∀ b, |q b| ≤ J) →
            Tendsto (fun k => ∫ b, f b.1 * q b.2
                ∂wpSameSurfaceBallPairLaw SB C₀ (gs k) (ns k) (hs k) r s)
              atTop (𝓝 ((∫ x, f (hyperbolicBall C₀ x r) ∂L) *
                ∫ x, q (hyperbolicBall C₀ x s) ∂L))) ∧
          ∀ (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f q : BorelWindowTest R j),
            let μ k := wpProbability G (gs k) (ns k)
            let a k := physicalArea (gs k) (ns k)
            let α (e : BorelWindowTest R j) :=
              (∫ a, extendWindowTest e.val a ∂expectedFactorialMeasure
                ((η p).map (fun Gamma => primitiveConfigurationExact Gamma R)) j) -
              ((p.val/(2*Real.pi*(2+p.val))) *
                WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j e.val +
                WP.V5.Local.AnnularVariance.annularLimit (G := G) p.val R j e.val)
            (∀ e : BorelWindowTest R j, α e =
              (p.val/(2*Real.pi*(2+p.val))) * fullPrintedPlanarFormula F p.val R hR j hj e) ∧
            Tendsto (fun k => ∫ X,
              originalLeadingDisjointSignedSum W0 (hs k) R j f q X/(a k)^2 ∂μ k)
                atTop (𝓝 (α f*α q)) ∧
            Tendsto (fun k => ∫ X,
              physicalSignedPairSum (A.model (gs k) (ns k) X) (AC.complete_domain (gs k) (ns k) X)
                (SB.regularity (gs k) (ns k) (hs k) X) (support (gs k) (ns k) X)
                R R j j (extendWindowTest f.val) (extendWindowTest q.val)/(a k)^2 ∂μ k)
                atTop (𝓝 (α f*α q)) := by
  obtain ⟨F, hRep, η, hLimits⟩ := exists_actual_quenched_and_original_pair_limits A T AC SB W0 MI S
  exact ⟨(fun g n X => WP.V5.Stage1.FinitePrimitive.originalSupportingPieces (A.model g n X)
    (AC.complete_domain g n X) (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)),
    F, hRep, η, hLimits⟩

include MI S in
/-- One native quotient IRS supplies both (20.1)–(20.2) and the exact
two-factor mixed moment of the two original area-rooted statistics.
The nonannular factor is the residual of this IRS's factorial mean
after subtracting the parabolic and annular contributions. -/
theorem exists_actual_quenched_and_original_mixed_limits :
    ∃ η : {lam : ℝ // 0 < lam} → Measure SurfaceGroup,
      ∀ p : {lam : ℝ // 0 < lam},
        let L := unframedQuotientLaw C₀ (η p)
        IsSurfaceIRS (η p) ∧ AnnealedAt SB C₀ p.val L ∧
        IsUnimodularHyperbolicLaw C₀ L ∧ QuenchedAt SB C₀ p.val L ∧
        ∀ (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)),
          Tendsto gs atTop atTop →
          Tendsto (fun m => cuspDensity (gs m) (ns m)) atTop (𝓝 p.val) →
          ∀ (R U : ℝ) (_hR : 0 ≤ R) (_hU : 0 ≤ U) (j k : ℕ) (_hj : 0 < j) (_hk : 0 < k)
            (f : BorelWindowTest R j) (q : BorelWindowTest U k),
            let α :=
              (∫ a, extendWindowTest f.val a ∂expectedFactorialMeasure
                ((η p).map (fun Γ => primitiveConfigurationExact Γ R)) j) -
              ((p.val/(2*Real.pi*(2+p.val))) *
                WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f.val +
                annularLimit (G := G) p.val R j f.val)
            Tendsto (fun m => ∫ X, originalNonannularStatistic SB (hs m) X R j f.val *
              originalAnnularStatistic A X U k q.val ∂wpProbability G (gs m) (ns m))
              atTop (𝓝 (α * annularLimit (G := G) p.val U k q.val)) := by
  obtain ⟨F, hF, η, hη⟩ := exists_actual_quenched_and_original_pair_limits A T AC SB W0 MI S
  refine ⟨η, fun p => ?_⟩
  obtain ⟨hIRS, hA, hMTP, hQ, _, hPrinted, _⟩ := hη p
  refine ⟨hIRS, hA, hMTP, hQ, fun gs ns hs hg hd R U hR hU j k hj hk f q => ?_⟩
  intro α
  have hα : α = (p.val/(2*Real.pi*(2+p.val))) * fullPrintedPlanarFormula F p.val R hR j hj f := by
    dsimp only [α]
    rw [hPrinted R hR j hj f,annularLimit,
      WP.V5.PlanarLimit.annular_printed_density p.val R j f,fullPrintedLimitFunctional,
      add_sub_cancel_left]
  rw [hα]
  exact original_annular_nonannular_mixed_limit A T AC SB W0 MI S F hF gs ns hs hg
    p.val p.property hd R U hR hU j k hj hk f q

include MI S in
/-- The physical leading mixed exterior moment also reads the same native
annealed and quenched IRS. Its nonannular factor is recovered from that
IRS's factorial mean, and both root factors allow signed tests. -/
theorem exists_actual_quenched_and_original_mixed_leading_limits :
    ∃ η : {lam : ℝ // 0 < lam} → Measure SurfaceGroup,
      ∀ p : {lam : ℝ // 0 < lam},
        let L := unframedQuotientLaw C₀ (η p)
        IsSurfaceIRS (η p) ∧ AnnealedAt SB C₀ p.val L ∧
        IsUnimodularHyperbolicLaw C₀ L ∧ QuenchedAt SB C₀ p.val L ∧
        ∀ (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)),
          Tendsto gs atTop atTop →
          Tendsto (fun m => cuspDensity (gs m) (ns m)) atTop (𝓝 p.val) →
          ∀ (R U : ℝ) (_hR : 0 ≤ R) (_hU : 0 ≤ U) (j k : ℕ) (_hj : 0 < j) (_hk : 0 < k)
            (f : BorelWindowTest R j) (q : BorelWindowTest U k),
            let α :=
              (∫ a, extendWindowTest f.val a ∂expectedFactorialMeasure
                ((η p).map (fun Γ => primitiveConfigurationExact Γ R)) j) -
              ((p.val/(2*Real.pi*(2+p.val))) *
                WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f.val +
                annularLimit (G := G) p.val R j f.val)
            let M m (a : BorelWindowTest R j) (b : BorelWindowTest U k) :=
              originalMixedLeadingMoment A T AC SB W0 (hs m) R U j k a b
            Tendsto (fun m => M m (positiveTest f) (positiveTest q) -
                M m (positiveTest f) (negativeTest q) - M m (negativeTest f) (positiveTest q) +
                M m (negativeTest f) (negativeTest q))
              atTop (𝓝 (α * annularLimit (G := G) p.val U k q.val)) := by
  obtain ⟨F, hF, η, hη⟩ := exists_actual_quenched_and_original_pair_limits A T AC SB W0 MI S
  refine ⟨η, fun p => ?_⟩
  obtain ⟨hIRS, hA, hMTP, hQ, _, hPrinted, _⟩ := hη p
  refine ⟨hIRS, hA, hMTP, hQ, fun gs ns hs hg hd R U hR hU j k hj hk f q => ?_⟩
  intro α M
  have hα : α = (p.val/(2*Real.pi*(2+p.val))) * fullPrintedPlanarFormula F p.val R hR j hj f := by
    dsimp only [α]
    rw [hPrinted R hR j hj f,annularLimit,
      WP.V5.PlanarLimit.annular_printed_density p.val R j f,fullPrintedLimitFunctional,
      add_sub_cancel_left]
  rw [hα]
  exact original_signed_mixed_leading_exterior_limit A T AC SB W0 MI S F hF gs ns hs hg
    p.val p.property hd R U hR hU j k hj hk f q

end CommonLaw

/-- Literal (20.2) on the native quotient metric and physical area, for a
native source bundle built from the measurability of the actual deck groups. -/
theorem wp_local_quenched_of_measurableDeck
    (hDeck : ∀ g n, WP.Stable g n → Measurable
      (fun X : G.Moduli g n (fun _ => 0) =>
        (sourceGroup (A.model g n X).surface
          (CollarLifted.actual_sourceDeck_regularity (A.model g n X).surface)).val))
    (W0 : ClassicalWPSource (sourceBundle_of_measurableDeck A AC.complete_domain hDeck))
    (MI : MirzakhaniIntegration G H T) (S : ClassicalBorderedSlices W0) :
    LocalQuenchedTarget (sourceBundle_of_measurableDeck A AC.complete_domain hDeck)
      quotientClassicalGeometry :=
  ActualFullConcentration.actual_local_quenched_target A T AC
    (sourceBundle_of_measurableDeck A AC.complete_domain hDeck) W0 MI S quotientClassicalGeometry

end WP.V5.Stage1.OriginalLeadingPair
