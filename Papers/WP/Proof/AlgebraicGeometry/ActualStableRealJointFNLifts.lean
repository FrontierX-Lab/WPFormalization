import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNTwist
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPointwise

/-! Deducing the weighted branch Jacobians from local contractions of the actual twist flows. -/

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

variable {m : ℕ} {H Q : Type} (W : (domains hr).FiniteCover m)
  {p : RealModel (WP.dimension g n) → Q} {D : Set (RealModel (WP.dimension g n))}
  {π : Fin m → RealModel (WP.dimension g n) → Q}
  {α : Fin m → RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2}

def Tiling.weight {d : ℕ} {D' : Set (RealModel d)} {p' π' : RealModel d → Q}
    {u : RealModel d → ℝ} (T : Tiling D' p' π' u) (w : RealModel d → ℝ) :
    Tiling D' p' π' (fun z => u z * w z) where
  branch := T.branch
  disjoint := T.disjoint
  covers := by
    filter_upwards [T.covers] with y hy
    intro h hn
    exact hy h (left_ne_zero_of_mul hn)

/-- Smooth local assignments of marked curves, with isomorphisms for their sheet labels. -/
structure Lifts (D : Set V) (p : V → Q) (π : Fin m → V → Q) (H : Type) where
  tiles : ∀ i, H → Tiling D p (π i) (W.normalized (comparisons hr) i).realWeight
  labelled : ∀ᵐ x : V, x ∈ D →
    ∃ (k : Index (families hr)) (z : Model (WP.dimension g n)),
      z ∈ (domains hr k).coordinates.domain ∧
      ∀ i, ∃ e : Hits (tiles i) x ≃
        (domains hr).Sheets k (W.piece i).target z (W.piece i).support,
        ∀ t, complexify _ (read (tiles i) x t) = (e t).1.val

def Lifts.Compatible (U : Lifts hr W D p π H)
    (α : Fin m → V → Alt (WP.dimension g n) 2) : Prop :=
  ∀ᵐ x : V, x ∈ D → ∀ i a j, x ∈ ((U.tiles i a).branch j).source →
    let B := (U.tiles i a).branch j
    Contractions g n (α i (B.lift x)) (B.deriv x) ∧ 0 ≤ liouville (α i (B.lift x))

def derivativeDensity (α : Fin m → V → Alt (WP.dimension g n) 2) (i : Fin m) (z : V) :=
  liouville (α i z)

def Lifts.registration (U : Lifts hr W D p π H) (h : U.Compatible hr W α) :
    Registration (comparisons hr) W D p π (derivativeDensity α) H where
  tiles i a := (U.tiles i a).weight (derivativeDensity α i)
  labelled := U.labelled
  jacobian := by
    filter_upwards [h] with x hx
    intro h' i a j hj
    obtain ⟨hc,ha⟩ := hx h' i a j hj
    exact signed_jacobian hc ha

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
