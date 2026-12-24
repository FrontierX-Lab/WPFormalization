import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeRegular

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
    {C : StableMarkedCurveFamily k₀ g n}

local notation "X" => C.prestable.curve
local notation "q" => C.prestable.projection
local notation "M" => Surface hr C
local notation "ev" => actualMarkedOpenEvaluation


open IsManifold
variable {x : Surface hr C} {U : C.prestable.curve.Opens} {f g₁ : Surface hr C → ℂ}

theorem read_restrict {V : C.prestable.curve.Opens} (h : V ≤ U) (t : Γ(X,U))
    (hx : site x ∈ V) : readSection (actualPoleRestrict h t) x = readSection t x := by
  rw [readSection,readSection,dite_eq_left (in_open.mp hx),dite_eq_left (in_open.mp (h hx))]
  change (x.point.appLE V ⊤ _ ≫ (Scheme.ΓSpecIso _).hom)
    ((X).presheaf.map (homOfLE h).op t) = _
  rw [← ConcreteCategory.comp_apply,← Category.assoc,Scheme.Hom.map_appLE]
  rfl

theorem basic_mem (t : Γ(X,U)) (hx : site x ∈ U) (h : readSection t x ≠ 0) :
    site x ∈ (X).basicOpen t := by
  have hm := in_open.mp hx
  rw [readSection,dite_eq_left hm] at h
  have ha : ¬ IsNilpotent (x.point.appLE U ⊤ hm t) := by
    intro hh
    exact h (isNilpotent_iff_eq_zero.mp (hh.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom))
  rw [(k₀).isNilpotent_iff_basicOpen_eq_bot_of_isCompact (Set.toFinite _).isCompact] at ha
  have he : (k₀).basicOpen (x.point.appLE U ⊤ hm t) = x.point ⁻¹ᵁ (X).basicOpen t := by
    change (k₀).basicOpen ((k₀).presheaf.map (homOfLE hm).op (x.point.app U t)) = _
    rw [Scheme.basicOpen_res,top_inf_eq,Scheme.preimage_basicOpen]
  rw [he] at ha
  by_contra hn
  apply ha
  apply bot_unique
  intro y hy
  rw [Subsingleton.elim y o] at hy
  exact False.elim (hn hy)

theorem read_ground (a : ℂ) (hx : site x ∈ U) :
    readSection (affineGroundConstants q U a) x = a := by
  rw [readSection,dite_eq_left (in_open.mp hx)]
  exact actualMarkedOpenEvaluation_ground _ _ x.ground _ _ _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
