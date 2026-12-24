import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedBound

/-! A short mixed primitive axis transports back to the original reference. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace WP.Geometry.HyperbolicGaps.Normal.BasedPair
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.GenuineChildCut
open WP.V5.Local.WPSource WP.V5.Local.WeilPetersson WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP Physical.Holonomy.Goldman.Periods.Filling
open ShortExit

namespace Mixed

open Leading.Fixed.Trinion.Walk
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicThin Axial Axial.Classification
variable {n : ℕ} {R₀ : CofiniteSurfaceGroup} {P : PeripheralSystem R₀.val n}
  {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)
local notation "D₀" => Deck (Subtype.val R₀)
local notation "Y" => BorderedWP.markedImage ρ
local notation "M" => deckEquiv ρ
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


end Mixed

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
