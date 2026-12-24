import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckShortMeet

/-! A simultaneous simple cut on the original reference surface from short primitive words. -/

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

theorem short_family {k : ℕ} (d : Fin k → D₀) (hd : ∀ i, IsAxial (d i : PSL2))
    (hp : ∀ i, ∀ c : D₀, ∀ m : ℕ, 2 ≤ m → c ^ m ≠ d i)
    (ht : ∀ i, 2 < |Matrix.trace (lift ρ (d i)).val.val|)
    (hu : ∀ i, physicalLength (ρ.val.hom (d i)) < 1 / 2)
    (hn : ∀ i j, i ≠ j → ¬ pslConjugateOrInverse (d i) (d j)) :
    ∃ A : Fin k → PSLAxis (R₀).val, IsSimpleCut (R₀).val A ∧ ∀ i, (A i).deck = d i := by
  let c := fun i => lift ρ (d i)
  have hP (i) : translationLength (c i).val < 1 / 2 := by
    unfold translationLength c
    simpa only [physicalLength,lift_smul] using hu i
  have hm (i) (b : Γ) (m : ℕ) (hk : 2 ≤ m) : b ^ m ≠ c i := by
    obtain ⟨a,rfl⟩ := (lift ρ).surjective b
    exact fun hw => hp i a m hk ((lift ρ).injective ((map_pow _ _ _).trans hw))
  let A : Fin k → PSLAxis (Y) := fun i => {
    deck := (M) (d i)
    axis := hyperbolicAxis (c i).val (ht i)
    isometry := isometry_hyperbolicAxis _ _
    period := translationLength (c i).val
    period_pos := translationLength_pos _ (ht i)
    translates := fun s => (lift_smul ρ (d i) _).symm.trans
      (hyperbolicAxis_translates _ (ht i) s)
    primitive := by
      intro a m hk
      obtain ⟨b,rfl⟩ := (M).surjective a
      exact fun hw => hp i b m hk ((M).injective ((map_pow _ _ _).trans hw)) }
  have hdist (i : Fin k) (t : ℝ) :
      dist ((A i).axis t) ((c i).val • (A i).axis t) < 1/2 := by
    have hv : (c i).val • (A i).axis t = (A i).axis (t + (A i).period) :=
      hyperbolicAxis_translates _ (ht i) t
    rw [hv,(A i).isometry.dist_eq,Real.dist_eq,show t-(t+(A i).period) = -(A i).period by ring,
      abs_neg,abs_of_pos (A i).period_pos]
    exact hP i
  have hs : IsSimpleCut (Y) A := by
    constructor
    · intro i s h₁ t h₂ he
      apply short_axis_injOn (Γ) (c i) (A i).axis (A i).isometry (A i).period
        (A i).period_pos (hP i) (hyperbolicAxis_translates _ (ht i)) (hm i) h₁ h₂
      obtain ⟨a,ha⟩ := (Representation.projection_eq_iff (Y) ((A i).axis s) ((A i).axis t)).mp he
      obtain ⟨b,rfl⟩ := (M).surjective a
      exact (OrbitSurface.projection_eq_iff (Γ) _ _).mpr ⟨lift ρ b,(lift_smul ρ b _).trans ha⟩
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,⟨s,rfl⟩,rfl⟩ ⟨_,⟨t,rfl⟩,he⟩
    obtain ⟨a,ha⟩ := (Representation.projection_eq_iff (Y) _ _).mp he.symm
    obtain ⟨b,rfl⟩ := (M).surjective a
    exact hn i j hij (short_meet ρ _ _ b (hp i) (hp j) (ht j) _ _
      (hdist i s) (hdist j t) ((lift_smul ρ b _).trans ha))
  obtain ⟨F,_,hF⟩ := ρ.property.marking
  have he (a : Deck (Y)) (z : ℍ) :
      F.symm ((a : PSL2) • z) = ((M).symm a : PSL2) • F.symm z := by
    apply F.injective
    rw [F.apply_symm_apply,hF,F.apply_symm_apply]
    exact congrArg (fun e : Deck (Y) => (e : PSL2) • z) ((M).apply_symm_apply a).symm
  have hy (i) : (M).symm (A i).deck = d i := (M).symm_apply_apply (d i)
  have ha (i) : IsAxial ((M).symm (A i).deck : PSL2) := by
    rw [hy]
    exact hd i
  obtain ⟨B,hB,hB'⟩ := exists_geometrically_transported_simple_axes (Y) (R₀).val
    A hs (M).symm F.symm he ha
  exact ⟨B,hB',fun i => (hB i).trans (hy i)⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
