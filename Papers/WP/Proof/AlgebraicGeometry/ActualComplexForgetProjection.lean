import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetLocalCoordinates

/-! Simultaneous projection charts for forgetting a marking, with the original affine models. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

variable {P : Pieces Y d} {Q : Pieces Z e}

def old (H : DropSystem g n) (Q : Pieces Z e) (i : Index Z) : Family g n where
  base := (Q.family i).base
  noetherian := (Q.family i).noetherian
  «ground» := (Q.family i).ground
  family := by
    let _ := reduced_piece Q i
    exact (H.obj (Q.family i)).old

instance old_affine (H : DropSystem g n) (Q : Pieces Z e) (i : Index Z) :
    IsAffine (old H Q i).base := by exact (Q i).affine

abbrev Projection (H : DropSystem g n) (Q : Pieces Z e) (P : Pieces Y d) :=
  ∀ i : Index Z, Landing (old H Q i) (Q i).coordinates P

def smaller (Q : Pieces Z e) (s : ∀ i : Index Z, Shrink (Q i).coordinates.domain (Q i).x) :
    Pieces Z e := fun i =>
  { Q i with
    coordinates := cut (Q i).coordinates (s i)
    mem := (s i).start }

theorem project (hr : 2 < 2 * g + n) (H : DropSystem g n) (Q : Pieces Z e) (P : Pieces Y d)
    (hY : chartAtlas Y) :
    ∃ s : ∀ i : Index Z, Shrink (Q i).coordinates.domain (Q i).x,
      Nonempty (Projection H (smaller Q s) P) := by
  choose s hs using fun i => land_at hr (old H Q i) P hY (Q i).coordinates (Q i).mem
  exact ⟨s, ⟨fun i => (hs i).some⟩⟩

namespace Projection

variable {H : DropSystem g n} (F : Projection H Q P)

def onIndex (i : Index Z) := (F i).chart.target

def onChart (i : Index Z) := (F i).map

theorem mapsChart (i : Index Z) : Set.MapsTo (F.onChart i)
    (Q i).coordinates.domain (P (F.onIndex i)).coordinates.domain :=
  (F i).maps

theorem analytic (i : Index Z) :
    AnalyticOnNhd ℂ (F.onChart i) (Q i).coordinates.domain := (F i).analytic

def contracted (i : Index Z) {x : Model e} (hx : x ∈ (Q i).coordinates.domain) :
    cartesianStableFamily (old H Q i).family ((Q i).coordinates.point x) ⟶
      P.curve (F.onIndex i) (F.onChart i x) := by
  have m := ((F i).chart.span.reindex ((F i).point x)).onCartesianFamilies
  change cartesianStableFamily (old H Q i).family ((F i).point x ≫ (F i).chart.span.left) ⟶
    cartesianStableFamily (P.family (F i).chart.target).family
      ((F i).point x ≫ (F i).chart.span.right) at m
  rw [(F i).left _ hx,(F i).right _ hx] at m
  exact m

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
