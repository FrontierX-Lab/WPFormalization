import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeCoordinate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeRestriction

/-! Comparison of regular sections with analytic functions on a smooth compact curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ} {hr : 2 < 2 * g + n}
    {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

local notation "X" => C.prestable.curve
local notation "q" => C.prestable.projection
local notation "M" => Surface hr C
local notation "ev" => actualMarkedOpenEvaluation


open IsManifold
variable {x : Surface hr C} {U : C.prestable.curve.Opens} {f g₁ : Surface hr C → ℂ}

variable (D : Disk C.prestable.projection)


local notation "R₀" => domain D
local notation "e" => diskChart hr C D

def centered (x : M) : Γ(X,R₀) :=
  parameter D - affineGroundConstants q (R₀) (D.c + (e) x)

theorem centered_value (x : M) {y : M} (hy : y ∈ (e).source) :
    readSection (centered D x) y = (e) y - (e) x := by
  have hz : (e) y ∈ ball (0 : ℂ) D.r := (e).map_source hy
  have hd := disk_open (hr := hr) D hz
  have hp := parameter_value (hr := hr) D hz
  rw [(e).left_inv hy] at hd hp
  have hc := read_ground (D.c + (e) x) hd
  rw [readSection,dite_eq_left (in_open.mp hd)] at hp hc
  rw [readSection,dite_eq_left (in_open.mp hd),centered,map_sub,hp,hc,add_sub_add_left_eq_sub]

theorem centered_mem (hx : x ∈ (e).source) {y : M} (hy : y ∈ (e).source) (hne : y ≠ x) :
    site y ∈ (X).basicOpen (centered D x) := by
  have hd := disk_open (hr := hr) D (show (e) y ∈ ball (0 : ℂ) D.r from (e).map_source hy)
  rw [(e).left_inv hy] at hd
  apply basic_mem _ hd
  rw [centered_value D x hy,sub_ne_zero]
  exact fun h => hne ((e).injOn hy hx h)

theorem centered_open (hx : x ∈ (e).source) :
    ((X).basicOpen (centered D x) : Set (X)).Nonempty := by
  obtain ⟨z,hz,hn⟩ := (eventually_mem_nhdsWithin.and
    (((e).open_target.eventually_mem ((e).map_source hx)).filter_mono
      (nhdsWithin_le_nhds (s := {((e) x)}ᶜ)))).exists
  refine ⟨_,centered_mem D hx ((e).map_target hn) ?_⟩
  intro h
  exact hz (((e).right_inv hn).symm.trans (congrArg (e) h))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
