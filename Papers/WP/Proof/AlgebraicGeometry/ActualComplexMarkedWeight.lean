import Papers.WP.Proof.External.Classical.ActualLineSeparationNearDivisor
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedFundamentalIntegral

/-! Squared norms on real presentations of the marked cotangent lines. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision

open WP.External.TopPairing Pieces

variable {I A : Type} {d : ℕ} {C : OpenSmoothChartArrows I A (RealModel d)}
    {L M : OpenComplexLineFrames C}


structure Weight (L : OpenComplexLineFrames C) where
  value : I → RealModel d → ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (value i) (C.chart i)
  positive : ∀ i x, x ∈ C.chart i → 0 < value i x
  compatible : ∀ a x, x ∈ C.overlap a →
    value (C.source a) x = ‖L.changeFrame a x‖ ^ 2 * value (C.target a) (C.arrow a x)

namespace Weight

variable (w : Weight L) (s : OpenLineSection L)

def squared (i : I) (x : RealModel d) := ‖s.coord i x‖ ^ 2 * w.value i x

theorem smooth_sq (i : I) : ContDiffOn ℝ ∞ (w.squared s i) (C.chart i) :=
  ((s.smooth i).norm_sq ℝ).mul (w.smooth i)

theorem positive_sq {i : I} {x : RealModel d} (hx : x ∈ C.chart i)
    (hs : s.coord i x ≠ 0) : 0 < w.squared s i x :=
  mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hs)) (w.positive i x hx)

theorem invariant (a : A) (x : RealModel d) (hx : x ∈ C.overlap a) :
    w.squared s (C.source a) x = w.squared s (C.target a) (C.arrow a x) := by
  unfold squared
  rw [w.compatible a x hx, ← s.transform a x hx, norm_mul, mul_pow]
  ring

variable {J B : Type} {m : ℕ} {D : OpenSmoothChartArrows J B (RealModel m)}

def pull (F : OpenSmoothChartMap D C) : Weight (F.pullbackLineFrames L) where
  value j x := w.value (F.onIndex j) (F.onChart j x)
  smooth j := (w.smooth _).comp (F.smooth j) (F.mapsChart j)
  positive _ _ hx := w.positive _ _ (F.mapsChart _ hx)
  compatible a x hx := by
    have h := w.compatible (F.onArrow a) _ (F.mapsOverlap a hx)
    rw [F.source_eq,F.target_eq,F.commutes a x hx] at h
    exact h

end Weight

variable {g n N : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}
    (R : P.Pairs) [∀ i, LocallyOfFiniteType (Y i).ground]

abbrev markedLine (j : Fin n) := (realMarked R).line j (realFrames R j)

def markedWeight (U : FiniteCover P N) (j : Fin n) : Weight (markedLine R j) := by
  unfold markedLine
  rw [← change_real]
  let w := U.cutoffs.metric R j
  refine ⟨fun i x => w.normSq i (complexify d x),?_,fun _ _ hx => w.positive _ _ hx,?_⟩
  · intro i
    exact (w.smooth i).comp (complexify d).contDiff.contDiffOn (Set.mapsTo_preimage _ _)
  intro a x hx
  have h := w.compatible a (complexify d x) hx
  rw [Complex.normSq_eq_norm_sq] at h
  change _ = ‖(line R j).changeFrame a (complexify d x)‖ ^ 2 *
    w.normSq _ (complexify d ((complexify d).symm _))
  rw [(complexify d).apply_symm_apply]
  exact h

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
