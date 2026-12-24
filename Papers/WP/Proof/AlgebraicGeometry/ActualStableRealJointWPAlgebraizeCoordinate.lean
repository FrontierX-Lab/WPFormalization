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
    {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

local notation "X" => C.prestable.curve
local notation "q" => C.prestable.projection
local notation "M" => Surface hr C
local notation "ev" => actualMarkedOpenEvaluation


open IsManifold
variable {x : Surface hr C} {U : C.prestable.curve.Opens} {f g₁ : Surface hr C → ℂ}

variable (D : Disk C.prestable.projection)

abbrev domain : C.prestable.curve.Opens := D.j ''ᵁ (⊤ : D.U.Opens)

local notation "R₀" => domain D
local notation "e" => diskChart hr C D

def parameter : Γ(X,R₀) :=
  (D.j.appIso ⊤).inv.hom (D.A.projection.appTop.hom
    ((Scheme.ΓSpecIso (Poly 1)).inv.hom (MvPolynomial.X 0)))

theorem disk_open {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r) :
    site ((diskChart hr C D).symm z) ∈ (R₀) := by
  apply in_open.mpr
  change ⊤ ≤ (parametrization hr D z).point ⁻¹ᵁ (R₀)
  rw [param_point hr D hz,Disk.point,domain,Scheme.Hom.comp_preimage,
    Scheme.Hom.preimage_image_eq]
  simp

theorem parameter_value {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r) :
    readSection (parameter D) ((diskChart hr C D).symm z) = D.c + z := by
  have hu := in_open.mp (disk_open (hr := hr) D hz)
  rw [readSection,dite_eq_left hu]
  have h₁ : ((e).symm z).point = D.localPoint z ≫ D.j := param_point hr D hz
  have h₂ : ((e).symm z).point.appLE (R₀) ⊤ hu =
      (D.j.appIso ⊤).hom ≫ (D.localPoint z).appTop := by
    rw [Scheme.Hom.appIso_hom']
    have h₀ : (D.localPoint z).appTop =
        (D.localPoint z).appLE ⊤ ⊤ (by simp) := (Scheme.Hom.appLE_eq_app _).symm
    rw [h₀,Scheme.Hom.appLE_comp_appLE]
    congr 1
  let w := D.localPoint z ≫ D.A.projection
  have he : coord w 0 = complexPointEval w
      ((Scheme.ΓSpecIso (Poly 1)).inv.hom (MvPolynomial.X 0)) := by
    have h := Scheme.ΓSpecIso_inv_naturality (Spec.preimage w)
    rw [Spec.map_preimage] at h
    have h' : (Scheme.ΓSpecIso (Poly 1)).inv ≫
        w.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom = Spec.preimage w := by
      rw [← Category.assoc,← h,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact (ConcreteCategory.congr_hom h' (MvPolynomial.X 0)).symm
  have hc : coord w 0 = D.c + z := congrFun (D.A.read_point
    (D.inside z (ball_subset_closedBall hz))) 0
  rw [← hc,he,actualMarkedOpenEvaluation,h₂]
  let v := (Scheme.ΓSpecIso (Poly 1)).inv.hom (MvPolynomial.X 0)
  change ((D.j.appIso ⊤).inv ≫ ((D.j.appIso ⊤).hom ≫
    (D.localPoint z).appTop) ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
      (D.A.projection.appTop.hom v) = _
  rw [Category.assoc,Iso.inv_hom_id_assoc]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
