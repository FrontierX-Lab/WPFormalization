import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNSheets

/-! Counting curve isomorphisms converts the local Jacobian law to the measure identity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

variable {d : ℕ} {Q : Type} {p π : RealModel d → Q} {D : Set (RealModel d)}
local notation "E" => RealModel d

open Pieces
variable {H : Type} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d} {m : ℕ}
  {πs : Fin m → RealModel d → Q} {δ : Fin m → RealModel d → ℝ}

def weighted (R : P.Pairs) (W : P.FiniteCover m) (δ : Fin m → E → ℝ) (i : Fin m) (z : E) : ℝ :=
  (W.normalized R i).realWeight z * δ i z

theorem weighted_measurable (R : P.Pairs) (W : P.FiniteCover m) (hδ : ∀ i, Measurable (δ i))
    (i : Fin m) : Measurable (weighted R W δ i) :=
  (W.normalized R i).smoothReal.continuous.measurable.mul (hδ i)

/-- The data here only concern the local lifts, their individual Jacobians, and their labels. -/
structure Registration (R : P.Pairs) (W : P.FiniteCover m)
    (D : Set E) (p : E → Q) (πs : Fin m → E → Q) (δ : Fin m → E → ℝ) (H : Type) where
  tiles : ∀ i, H → Tiling D p (πs i) (weighted R W δ i)
  labelled : ∀ᵐ x : E, x ∈ D →
    ∃ (k : Index Y) (z : Model d), z ∈ (P k).coordinates.domain ∧
      ∀ i, ∃ e : Hits (tiles i) x ≃ P.Sheets k (W.piece i).target z (W.piece i).support,
        ∀ t, complexify d (read (tiles i) x t) = (e t).1.val
  jacobian : ∀ᵐ x : E, x ∈ D → ∀ i a j, x ∈ ((tiles i a).branch j).source →
    |(((tiles i a).branch j).deriv x).det| * δ i (((tiles i a).branch j).lift x) = 1

namespace Registration

variable {R : P.Pairs} {W : P.FiniteCover m} (U : Registration R W D p πs δ H)

theorem trace_one :
    ∀ᵐ x : E, x ∈ D → (∑ i, ∑' a : H, (U.tiles i a).density x) = 1 := by
  filter_upwards [U.labelled,U.jacobian] with x hx hJ
  intro h
  obtain ⟨k,z,hz,he⟩ := hx h
  have e (i : Fin m) :
      (∑' a, (U.tiles i a).density x) = ENNReal.ofReal (mass R (W.normalized R i) k z) := by
    obtain ⟨e,he⟩ := he i
    apply density_sheets R _ _ (W.normalized R i) hz e he
    intro a j hj
    rw [weighted, mul_left_comm, hJ h i a j hj, mul_one]
  simp_rw [e]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mass_sheets_nonneg R (W.normalized R i) hz),
    W.partition R hz, ENNReal.ofReal_one]

variable [MeasurableSpace Q]

include U in
theorem measure [Finite H] [Nonempty H] (hp : Measurable p)
    (hπ : ∀ i, Measurable (πs i)) (hδ : ∀ i, Measurable (δ i))
    (hD : MeasurableSet D) (hI : MeasurableSet (p '' D)) :
    (push πs (weighted R W δ)).restrict (p '' D) =
      (Nat.card H : ℝ≥0∞)⁻¹ • (volume.restrict D).map p :=
  trace_measure U.tiles hp hπ (weighted_measurable R W hδ) hD hI U.trace_one

end Registration

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
