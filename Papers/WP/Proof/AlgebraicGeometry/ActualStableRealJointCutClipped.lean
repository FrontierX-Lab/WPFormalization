import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutJointFN

/-! Simultaneous smooth cuts of the actual pairing for any subset of a pants decomposition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint

namespace Holonomy.Goldman.Periods

variable {g n : ℕ} {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)
  {x : RealModel (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z" => coords F ∘ m
local notation "d₀" => WP.dimension g n
open Origin

open Surgery

variable {κ : Type} [Fintype κ]

def clipped (m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L)
    (x : RealModel d₀) (Ω : Alt d₀ 2) (I : κ ↪ Fin d₀) (a δ : κ → ℝ) :=
  Ω + ∑ i, realModelOneWedge (fderiv ℝ (fun y => Surgery.correction (a i) (δ i)
      (cuff D (I i) (m y) ^ 2 / 2)) x)
    (angleForm (fun y => raw F (m y) (I i) / cuff D (I i) (m y)) x)

theorem clipped_density (h : ContDiffAt ℝ 1 (Z) x) (Ω : Alt d₀ 2)
    (he : ∀ v w, Ω ![v, w] = cuffPairing F m x v w)
    (I : κ ↪ Fin d₀) (a δ : κ → ℝ) (hδ : ∀ i, 0 < δ i) :
    liouville (clipped F m x Ω I a δ) =
      mask a δ (fun i y => cuff D (I i) (m y) ^ 2 / 2) x * liouville Ω := by
  have hl (i y) : (Z) y (ordered d₀ (.inl (I i))) = cuff D (I i) (m y) := coords_cuff F _ _
  have ht (i y) : (Z) y (ordered d₀ (.inr (I i))) = raw F (m y) (I i) := by
    change (split g n (coords F (m y))).2 (I i) = _
    rw [coords, MeasurableEquiv.apply_symm_apply]
    rfl
  have hv (i) : 0 < cuff D (I i) (m x) := by
    rw [← chart_length F]
    exact (F.chart _).property _
  let μ := fun i y => cuff D (I i) (m y) ^ 2 / 2
  have hm (i) : waistMoment (I i) ∘ (Z) = μ i :=
    funext fun y => by rw [Function.comp_apply, waistMoment, hl]
  have ha (i) : waistAngle (I i) ∘ (Z) = fun y => raw F (m y) (I i) / cuff D (I i) (m y) :=
    funext fun y => by rw [Function.comp_apply, waistAngle, ht, hl]
  let s := fun i => factor (a i) (δ i) (μ i x) - 1
  have hd (i) : fderiv ℝ (fun y => Surgery.correction (a i) (δ i)
      (cuff D (I i) (m y) ^ 2 / 2)) x =
      s i • fderiv ℝ (waistMoment (I i) ∘ (Z)) x := by
    have hf : DifferentiableAt ℝ (μ i) x := by
      rw [← hm]
      exact (moment_deriv _ _).differentiableAt.comp x (h.differentiableAt one_ne_zero)
    have hh := (correction_deriv (hδ i) (a i) (μ i x)).hasFDerivAt.comp x hf.hasFDerivAt
    change fderiv ℝ (Surgery.correction (a i) (δ i) ∘ μ i) x = _
    rw [hh.fderiv, hm]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [s, mul_comm]
  rw [clipped, pull_waist F h Ω he]
  simp_rw [hd, ← ha]
  rw [joint_pull (h.differentiableAt one_ne_zero) I (fun i => (hl i x).symm ▸ hv i) s]
  have hs (i) : 1 + s i = factor (a i) (δ i) (μ i x) := by unfold s; ring
  simp_rw [hs]
  rfl

end Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
