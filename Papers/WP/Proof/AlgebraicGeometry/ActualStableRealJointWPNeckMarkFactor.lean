import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianTransport

/-! Compare the collision divisor directly with the annular model at a prescribed node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop

open ComplexEtale Forget Forget.Fibre Pieces Clutch.Contract
open Collision (stable_succ)
open WP.Geometry.Prestable

attribute [local instance] finiteType PointedPrestableFamily.lfp

variable {g n : ℕ} (hr : 2 < 2 * g + n)
    (i : Index (families (stable_succ hr))) {x : Model (WP.dimension g (n + 1))}
local notation "Q" => source hr
local notation "D₀" => Projection.model (stableSystem hr) (source hr) i
local notation "G" => StableMarkedFamilyOver.family (Pieces.family (source hr) i)
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "j₁" => complexify (WP.dimension g (n + 1))

open Smoothing Physical.Poincare
local notation "V" => Model (WP.dimension g (n + 1))



theorem node_factor (hx : x ∈ (Q i).coordinates.domain) (t : Fin n)
    (p : Point (G).prestable.curve) (hp : p o ∉ (G).prestable.projection.smoothLocus)
    (he : p ≫ (D₀).c = (Q i).coordinates.point x ≫ (D₀).old.prestable.marks t) :
    ∃ M : Sheet.ModelAt (G) p, ∃ u : V → ℂ, AnalyticAt ℂ u x ∧ u x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, (sectionAt hr t).coord i ((j₁).symm y) =
        M.pair.parameter ((Q i).coordinates.point y) * u y := by
  have hz := node_section hr i hx t p hp he
  obtain ⟨a,ha,h⟩ := section_tail hr i hx t hz
  let B := (forget hr).fixed i hx (𝟙 _)
  let q := a.val ≫ SmoothingDensity.inc (G)
  have hq : q o ∉ (G).prestable.projection.smoothLocus := by
    have h' : q o ∈ Set.range (SmoothingDensity.inc (G)) := ⟨_,rfl⟩
    rw [SmoothingDensity.inc_range] at h'
    exact h'
  have hp' : p ≫ (G).prestable.projection = B.x := by
    rw [← (D₀).over_base,← Category.assoc,he,Category.assoc,(D₀).old.prestable.section_eq]
    exact Category.comp_id B.x
  have hq' : q ≫ (G).prestable.projection = B.x := (Category.assoc _ _ _).trans a.property
  have hx' : (forget hr).density i t x = 0 := by
    change (forget hr).density i t ((j₁) ((j₁).symm x)) = 0 at hz
    rwa [ContinuousLinearEquiv.apply_symm_apply] at hz
  have h₀ := (B.point_eq_iff t).mpr (((forget hr).zero_iff hr i t hx).mp hx')
  have heq : p = q := Projection.singular_image_injective B t h₀ p q hp hq hp' hq'
    (he.trans ha.symm)
  rw [heq]
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
