import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationGaugeDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedGaugeExtension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The determinant comparison on a generic retained curve extends to a regular unit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.SectionConormal WP.Geometry.Prestable
open ArbitraryLogarithmic

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation

variable {R : Type} [CommRing R] [IsIntegrallyClosed R] [Algebra ℂ R]
    {L : Type} [Field L] [Algebra R L] [IsFractionRing R L]
    {g n : ℕ} {S T : Scheme.{0}} (F : StableMarkedCurveFamily S g n)
    (G : StableMarkedCurveFamily T g (n + 1))
    (p : pt R ⟶ S) (q : pt R ⟶ T) (k : Fin (n + 1))
    (hr : 2 < 2 * g + n) (x : TripleFrame F) (v : TripleFrame G)
    (r : unit T ≅ markedCotangent G k)

local notation "f" => Spec.algebraMap R L
local notation "m" => f ≫ p
local notation "n₀" => f ≫ q
local notation "g₀" => cartesianStableFamily G n₀

include hr in
theorem value_regular
    (h : HasFiniteGeometricAutomorphisms (Relative.retained g₀ k))
    (e : cartesianStableFamily F m ≅ kept g₀ k h)
    {c : Chart g₀ k} (z : c.Upgrade h (across (x.read m) e)) :
    ∃ a : Rˣ, Units.map (algebraMap R L).toMonoidHom a = value F G m n₀ k h e x v r z := by
  let K := AlgebraicClosure L
  let _ : Algebra ℂ L := ((algebraMap R L).comp (algebraMap ℂ R)).toAlgebra
  let t := Spec.algebraMap L K
  obtain ⟨h₀,e₀,b,w,hw⟩ := value_extension F G m n₀ t k h e hr x v r z
  refine gauge_regular F G (t ≫ m) (t ≫ n₀) k hr x v r h₀ e₀ w p q rfl rfl _ ?_
  unfold t Spec.algebraMap at hw
  rw [Spec.preimage_map] at hw
  exact hw

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
