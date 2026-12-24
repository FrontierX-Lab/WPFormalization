import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSingleRegular

/-! Recover an alternating pairing from one oriented real coefficient on a complex line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open SmoothCurves

variable {d : ℕ}

def horizontal (d : ℕ) := (complexify d).symm (fun _ => (1 : ℂ))

theorem line_coordinates (hd : d = 1) (v : RealModel d) :
    ∃ a b : ℝ, v = a • horizontal d + b • rotation d (horizontal d) := by
  subst d
  let z := complexify 1 v 0
  refine ⟨z.re, z.im, (complexify 1).injective ?_⟩
  rw [map_add, map_smul, map_smul, complex_rotation, horizontal,
    ContinuousLinearEquiv.apply_symm_apply]
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simpa only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
    mul_one] using (Complex.re_add_im z).symm

theorem skew_expansion (B : RealModel d → Module.Dual ℝ (RealModel d))
    (hs : ∀ v w, B v w = -B w v) (e u : RealModel d) (a b c r : ℝ) :
    B (a • e + b • u) (c • e + r • u) = (a * r - b * c) * B e u := by
  have he : B e e = 0 := by linarith only [hs e e]
  have hu : B u u = 0 := by linarith only [hs u u]
  rw [map_add, map_smul, map_smul, hs _ e, hs _ u,
    map_add, map_add, map_smul, map_smul, map_smul, map_smul, he, hu, hs u e]
  simp only [smul_eq_mul]
  ring

theorem line_skew_unique (hd : d = 1)
    (B C : RealModel d → Module.Dual ℝ (RealModel d))
    (hs : ∀ v w, B v w = -B w v) (ht : ∀ v w, C v w = -C w v)
    (he : B (horizontal d) (rotation d (horizontal d)) =
      C (horizontal d) (rotation d (horizontal d))) (v w : RealModel d) : B v w = C v w := by
  obtain ⟨a, b, rfl⟩ := line_coordinates hd v
  obtain ⟨c, r, rfl⟩ := line_coordinates hd w
  rw [skew_expansion B hs, skew_expansion C ht, he]

theorem line_skew_positive (hd : d = 1) (B : RealModel d → Module.Dual ℝ (RealModel d))
    (hs : ∀ v w, B v w = -B w v)
    (hp : 0 < B (horizontal d) (rotation d (horizontal d))) (v : RealModel d) (hv : v ≠ 0) :
    0 < B v (rotation d v) := by
  obtain ⟨a, b, rfl⟩ := line_coordinates hd v
  have h : 0 < a ^ 2 + b ^ 2 := by
    by_contra! hn
    have ha : a = 0 := by nlinarith only [hn, sq_nonneg b]
    have hb : b = 0 := by nlinarith only [hn, sq_nonneg a]
    exact hv (by simp [ha, hb])
  rw [map_add, map_smul, map_smul, rotation_two, smul_neg, ← neg_smul,
    add_comm (a • SmoothCurves.rotation d _), skew_expansion B hs]
  exact mul_pos (by linarith only [h]) hp

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
