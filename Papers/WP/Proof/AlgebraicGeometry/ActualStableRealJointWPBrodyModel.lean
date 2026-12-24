import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyStable

/-! Stable marked models of the punctured normalization components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

local notation:max "pt " K:max => Spec (CommRingCat.of K)
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {g n : ℕ}

variable (q : X ⟶ k₀) [SmoothOfRelativeDimension 1 q]
    (P : PrestableFieldFibre q g) (s : Fin n → Point X) (hs : ∀ i, s i ≫ q = 𝟙 _)
    (hi : Function.Injective s) (hn : 0 < n)

include P hn hi hs in
theorem plane_model (hr : 2 < 2 * g + n) (a : ℂ → Point X) (ha : ∀ z, Plot a z)
    (hb : ∀ z, a z ≫ q = 𝟙 _) (ho : ∀ z i, a z ≠ s i) (z : ℂ) : a z = a 0 := by
  let A := pointed q P s hs hi hn
  let _ : SmoothOfRelativeDimension 1 A.projection :=
    inferInstanceAs (SmoothOfRelativeDimension 1 q)
  let B : StableMarkedCurveFamily k₀ g n := ⟨A,geometric_stable A hr hn⟩
  let _ : Smooth B.prestable.projection := SmoothOfRelativeDimension.smooth 1 q
  exact StableReal.Joint.Surface.punctured_plane hr B a ha hb ho z

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
