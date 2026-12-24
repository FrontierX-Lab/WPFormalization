import Papers.WP.Proof.External.Classical.ActualIntegratedComplementaryDegrees
import Papers.WP.Proof.External.Classical.ActualPullbackTensorChernClass

/-! Replace the cohomological correction identities by actual line isomorphisms
and pairwise choices of representatives with disjoint curvature supports. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.External.TopPairing
open WP.Geometry.Cohomology

def SeparateCurvatures {ι A : Type} {d : ℕ}
    {C : OpenSmoothChartArrows ι A (RealChartPoint d)}
    (L M : OpenComplexLineFrames C) : Prop :=
  ∃ (D : OpenComplexLineConnection C L) (E : OpenComplexLineConnection C M),
    ∀ i x, x ∈ C.chart i → D.curvature.val i x = 0 ∨ E.curvature.val i x = 0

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
theorem integralTests_of_marked_lines (hs : Stable g n)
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
    (hself : ∀ i : Fin n, SeparateCurvatures (N i) (M' i.succ))
    (hdis : ∀ i j, i ≠ j → SeparateCurvatures (N i) (N j))
    (hnew : ∀ i, SeparateCurvatures (M' 0) (N i)) :
    IntegralTestsAt (D.actualDMClasses (g := g) U k.firstChernQuotient w
      (fun i => (p i).firstChernQuotient) hw)
      (C.actualDMClasses (g := g) T k'.firstChernQuotient w'
        (fun i => (p' i).firstChernQuotient) hw') := by
  refine integralTests_of_complementary_degrees F T U hs _ w _ hw _ w' _ hw'
    (fun i => (E i).firstChernQuotient) hd hk he (F.chern_of_pullback_tensor k (p' 0) k' hl)
    (fun i => F.chern_of_pullback_tensor (p i) (E i) (p' i.succ) (hold i)) ?_ ?_ ?_
  · intro i
    obtain ⟨L, H, h⟩ := hself i
    exact (E i).mul_zero_of_separate_representatives (p' i.succ) L H h
  · intro i j hij
    obtain ⟨L, H, h⟩ := hdis i j hij
    exact (E i).mul_zero_of_separate_representatives (E j) L H h
  · intro i
    obtain ⟨L, H, h⟩ := hnew i
    exact (p' 0).mul_zero_of_separate_representatives (E i) L H h

end WP.External.TopPairing
