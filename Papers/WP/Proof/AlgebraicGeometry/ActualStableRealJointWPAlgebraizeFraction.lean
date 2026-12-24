import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeZeros
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeRestriction

/-! Represent an arbitrary section as a quotient on a dense principal open in any affine chart. -/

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

variable {U : C.prestable.curve.Opens} (hU : IsAffineOpen U)
set_option quotPrecheck false
local notation "R" => Γ(C.prestable.curve,U)

include hU in
theorem read_fraction (hr : 2 < 2 * g + n) (hu : (U : Set (X)).Nonempty)
    {V : C.prestable.curve.Opens} (hv : (V : Set (X)).Nonempty) (s : Γ(X,V)) :
    ∃ (a b : Γ(X,U)) (W : (X).Opens), (W : Set (X)).Nonempty ∧
      ∀ x : Surface hr C, site x ∈ W → readSection s x = readSection a x / readSection b x := by
  let _ := Moving.integral C
  obtain ⟨z,hz,hz'⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen hu hv
  obtain ⟨t,ht,hz₀⟩ := hU.exists_basicOpen_le (V := V) ⟨z,hz'⟩ hz
  let _ := hU.isLocalization_basicOpen t
  obtain ⟨m,a,ha⟩ := IsLocalization.Away.surj t (actualPoleRestrict ht s)
  have he : actualPoleRestrict ht s * actualPoleRestrict ((X).basicOpen_le t) (t ^ m) =
      actualPoleRestrict ((X).basicOpen_le t) a := by
    rw [map_pow]
    exact ha
  refine ⟨a,t ^ m,(X).basicOpen t,⟨z,hz₀⟩,fun x hx => ?_⟩
  have h₁ := read_restrict ht s hx
  have h₂ := read_restrict ((X).basicOpen_le t) (t ^ m) hx
  have h₃ := read_restrict ((X).basicOpen_le t) a hx
  obtain ⟨hxu,hn⟩ := read_ne_zero hU t hx
  have hm : readSection (t ^ m) x ≠ 0 := by
    rw [readSection,dite_eq_left (in_open.mp hxu),map_pow]
    rw [readSection,dite_eq_left (in_open.mp hxu)] at hn
    exact pow_ne_zero _ hn
  apply (eq_div_iff hm).mpr
  rw [← h₁,← h₂,← h₃,readSection,readSection,readSection,dite_eq_left (in_open.mp hx),
    dite_eq_left (in_open.mp hx),dite_eq_left (in_open.mp hx),← map_mul,he]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
