import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPairSeparate

/-! Short primitive holonomies at one point determine the same unoriented class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric

open IsManifold Developing
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicBoundary
open scoped Real
local notation "πi" => (Complex.ofReal Real.pi * Complex.I)
local notation "tw" => (2 * Complex.ofReal Real.pi * Complex.I)
local notation "SL₂" => SL(2, ℝ)

open Leading.Fixed.Trinion.Walk
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicThin Axial Axial.Classification
variable {n : ℕ} {R₀ : CofiniteSurfaceGroup} {P : PeripheralSystem R₀.val n}
  (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "D₀" => Deck (Subtype.val R₀)
local notation "Y" => BorderedWP.markedImage ρ
local notation "M" => markedReferenceDeckEquiv ρ
local notation "Γ" => linearGroup (Y)


open WP.Geometry.HyperbolicMargulis Axial.PrimitiveRoots FreeLoops

theorem short_meet (a b t : D₀)
    (ha : ∀ c : D₀, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ a)
    (hb : ∀ c : D₀, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ b)
    (ht : 2 < |Matrix.trace (lift ρ b).val.val|)
    (x y : ℍ) (hx : dist x ((lift ρ a).val • x) < 1 / 2)
    (hy : dist y ((lift ρ b).val • y) < 1 / 2)
    (he : (lift ρ t).val • x = y) : pslConjugateOrInverse a b := by
  have hp (d : Γ) (k : ℕ) (hk : 2 ≤ k) : d ^ k ≠ lift ρ b := by
    obtain ⟨c,rfl⟩ := (lift ρ).surjective d
    exact fun hw => hb c k hk ((lift ρ).injective ((map_pow _ _ _).trans hw))
  have hs : dist y ((lift ρ (t * a * t⁻¹)).val • y) < 1 / 2 := by
    rw [← he,map_mul,map_mul,map_inv]
    simpa only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul,
      (isometry_smul ℍ (lift ρ t).val).dist_eq] using hx
  have hh := deck_commute_of_small_displacement (Γ) (lift ρ b)
    (lift ρ (t * a * t⁻¹)) y hy hs
  obtain ⟨k,hk⟩ := (commute_iff_zpow_of_primitive_root (Γ) _ _ ht hp
    1 (by norm_num) (by simp) _).mp hh.symm
  have hu : t * a * t⁻¹ = b ^ k := (lift ρ).injective (by rw [map_zpow,hk])
  have hp' (c : D₀) (m : ℕ) (hm : 2 ≤ m) : c ^ m ≠ t * a * t⁻¹ := by
    intro h'
    apply ha ((MulAut.conj t).symm c) m hm
    rw [← map_pow,h']
    exact (MulAut.conj t).symm_apply_apply a
  rcases eq_or_inv_of_primitive_zpow b _ hp' k hu with h|h
  · exact ⟨t,Or.inl h.symm⟩
  have hu' := congrArg Inv.inv h
  simp only [mul_inv_rev,inv_inv,mul_assoc] at hu'
  exact ⟨t,Or.inr (by simpa only [mul_assoc] using hu'.symm)⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
