import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPrimitive
import Papers.WP.Proof.Geometry.ShortPrimitiveAxis

/-! A short primitive geodesic gives a literal simple axis on the original reference. -/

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

theorem short_simple (d : D₀) (hd : IsAxial (d : PSL2))
    (hp : ∀ c : D₀, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d)
    (ht : 2 < |Matrix.trace (lift ρ d).val.val|)
    (hu : physicalLength (ρ.val.hom d) < 1 / 2) :
    ∃ A : Fin 1 → PSLAxis (R₀).val, IsSimpleCut (R₀).val A ∧ ∀ j, (A j).deck = d := by
  let c := lift ρ d
  have hP : translationLength c.val < 1 / 2 := by
    unfold physicalLength at hu
    unfold translationLength c
    simpa only [lift_smul] using hu
  have hn (b : Γ) (k : ℕ) (hk : 2 ≤ k) : b ^ k ≠ c := by
    obtain ⟨a,rfl⟩ := (lift ρ).surjective b
    exact fun hw => hp a k hk ((lift ρ).injective ((map_pow _ _ _).trans hw))
  let A : PSLAxis (Y) := {
    deck := (M) d
    axis := hyperbolicAxis c.val ht
    isometry := isometry_hyperbolicAxis _ _
    period := translationLength c.val
    period_pos := translationLength_pos _ ht
    translates := fun s => (lift_smul ρ d _).symm.trans (hyperbolicAxis_translates _ ht s)
    primitive := by
      intro a k hk
      obtain ⟨b,rfl⟩ := (M).surjective a
      exact fun hw => hp b k hk ((M).injective ((map_pow _ _ _).trans hw)) }
  have hs : IsSimpleCut (Y) (fun _ : Fin 1 => A) := by
    refine ⟨fun _ s h₁ t h₂ he => ?_,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    apply short_axis_injOn (Γ) c A.axis A.isometry A.period A.period_pos hP
      (hyperbolicAxis_translates _ ht) hn h₁ h₂
    obtain ⟨a,ha⟩ := (Representation.projection_eq_iff (Y) (A.axis s) (A.axis t)).mp he
    obtain ⟨b,rfl⟩ := (M).surjective a
    exact (OrbitSurface.projection_eq_iff (Γ) _ _).mpr ⟨lift ρ b,(lift_smul ρ b _).trans ha⟩
  obtain ⟨F,_,hF⟩ := ρ.property.marking
  have he (a : Deck (Y)) (z : ℍ) :
      F.symm ((a : PSL2) • z) = ((M).symm a : PSL2) • F.symm z := by
    apply F.injective
    rw [F.apply_symm_apply,hF,F.apply_symm_apply]
    exact congrArg (fun e : Deck (Y) => (e : PSL2) • z) ((M).apply_symm_apply a).symm
  have hy : (M).symm A.deck = d := (M).symm_apply_apply d
  have ha : IsAxial ((M).symm A.deck : PSL2) := by
    rw [hy]
    exact hd
  obtain ⟨B,hB,hB'⟩ := exists_geometrically_transported_simple_axes (Y) (R₀).val
    (fun _ : Fin 1 => A)
    hs (M).symm F.symm he (fun _ => ha)
  exact ⟨B,hB',fun j => (hB j).trans hy⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
