import Papers.WP.Proof.External.Classical.ActualLineSeparationNearDivisor

/-! The original marked-line test uses disjoint section divisors and
trivializations of the two cotangent lines along each collision divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.External.TopPairing
open WP.Geometry.Cohomology

variable {g n : ℕ} {I J A B : Type}
  {C : OpenSmoothChartArrows I A (RealChartPoint (2 * dimension g (n + 1)))}
  {D : OpenSmoothChartArrows J B (RealChartPoint (2 * dimension g n))}
  (F : OpenSmoothChartMap C D)
  (T : C.evenClass (dimension g (n + 1)) →ₗ[ℝ] ℝ)
  (U : D.evenClass (dimension g n) →ₗ[ℝ] ℝ)

local notation "IC" => C.integrateEven (dimension g (n + 1)) T
local notation "ID" => D.integrateEven (dimension g n) U

set_option synthInstance.maxHeartbeats 240000 in
-- Identify the degree-two curvature classes in the two quotient rings.
set_option maxHeartbeats 5400000 in
-- Keep the bundles, connections and their homogeneous components on one chart map.
theorem integralTests_of_collision_divisors [Finite I] (hs : Stable g n)
    {K : OpenComplexLineFrames D} {K' : OpenComplexLineFrames C}
    {M : Fin n → OpenComplexLineFrames D} {M' : Fin (n + 1) → OpenComplexLineFrames C}
    {N : Fin n → OpenComplexLineFrames C}
    (k : OpenComplexLineConnection D K) (k' : OpenComplexLineConnection C K')
    (p : ∀ i, OpenComplexLineConnection D (M i)) (p' : ∀ i, OpenComplexLineConnection C (M' i))
    (E : ∀ i, OpenComplexLineConnection C (N i))
    (w : D.evenClass 1) (w' : C.evenClass 1)
    (hw : w = (2 * Real.pi ^ 2) • k.firstChernQuotient)
    (hw' : w' = (2 * Real.pi ^ 2) • k'.firstChernQuotient)
    (hd : ∀ x : D.evenClass (dimension g n), IC ((p' 0).inEvenRing *
      F.evenRingPullback (DirectSum.of D.evenClass (dimension g n) x)) =
        (2 * (g : ℝ) - 2 + n) * ID (DirectSum.of D.evenClass (dimension g n) x))
    (hk : ∀ i, 1 + i = dimension g n → ∀ x : D.evenClass i,
      IC ((p' 0).inEvenRing ^ 2 * F.evenRingPullback (DirectSum.of D.evenClass i x)) =
        ID (k.inEvenRing * DirectSum.of D.evenClass i x))
    (he : ∀ i, ∀ x : D.evenClass (dimension g n), IC ((E i).inEvenRing *
      F.evenRingPullback (DirectSum.of D.evenClass (dimension g n) x)) =
        ID (DirectSum.of D.evenClass (dimension g n) x))
    (hl : OpenComplexLineFrameIso K' ((F.pullbackLineFrames K).tensor (M' 0)))
    (hold : ∀ i : Fin n, OpenComplexLineFrameIso (M' i.succ)
      ((F.pullbackLineFrames (M i)).tensor (N i)))
    {S V : Type} [Fintype S] [Fintype V]
    (R : OpenAtlasIntegralCutoff C) (hr : R.Covers)
    (P : ∀ i, OpenComplexLinePartition (N i) S)
    (Q : ∀ i, OpenComplexLinePartition (M' i) V)
    (s : ∀ i, OpenLineSection (N i))
    (dis : ∀ i j, i ≠ j → ∀ a x, x ∈ C.chart a →
      (s i).coord a x ≠ 0 ∨ (s j).coord a x ≠ 0)
    (old : ∀ i : Fin n, SectionAlongZeros (s i) (M' i.succ))
    (new : ∀ i : Fin n, SectionAlongZeros (s i) (M' 0)) :
    IntegralTestsAt (D.actualDMClasses (g := g) U k.firstChernQuotient w
      (fun i => (p i).firstChernQuotient) hw)
      (C.actualDMClasses (g := g) T k'.firstChernQuotient w'
        (fun i => (p' i).firstChernQuotient) hw') := by
  exact integralTests_of_marked_lines F T U hs k k' p p' E w w' hw hw' hd hk he hl hold
    (fun i => (old i).separate (P i) (Q i.succ) R hr)
    (fun i j hij => (s i).separate_of_disjoint (s j) (P i) (P j) (dis i j hij))
    (fun i => ((new i).separate (P i) (Q 0) R hr).symm)

end WP.External.TopPairing
