import Papers.WP.Proof.AlgebraicGeometry.ActualValuedConicBranchMaps

/-! The two projective branches of a contracted conic over its zero fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))
open NonzeroProjectiveLine ProjectiveNodeComponents ProjectiveLineSpecialPoints
open ProjectiveComponentSpecialPoints NodeIntersection ComponentStability
open WP.AlgebraicGeometry.NodalH1
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

open scoped WP.Geometry.GeneralFieldFibre

variable {K : Type} [Field K] {X' Y' Z' : Scheme.{0}}
local notation "P" => projectiveLine K
local notation "k" => Spec (CommRingCat.of K)
local notation "π" => lineStructureMorphism K
local notation "o₀" => projectiveOrigin K

/-- A modification obtained by adding a single rational tail at a given
section of the original curve. The two closed components meet transversally. -/
structure Bubble (s : k ⟶ S) (f : Y ⟶ S) where
  main : S ⟶ Y
  tail : P ⟶ Y
  closed_main : IsClosedImmersion main
  closed_tail : IsClosedImmersion tail
  section_eq : main ≫ f = 𝟙 _
  tail_eq : tail ≫ f = π ≫ s
  meet : IsPullback s o₀ main tail
  cover : Set.range main ∪ Set.range tail = Set.univ

attribute [instance] Bubble.closed_main Bubble.closed_tail

namespace Exceptional

variable (σ : ℂ[X] →+* K) (hσ : σ X = 0)

local notation "o" => IsLocalRing.closedPoint K
local notation "F" => BaseChange.Fibre ℂ K σ
local notation "L" => RelativeP1.Line ℂ K σ
local notation "H" => RelativeP1.polynomialChart ℂ K σ
local notation "W₀" => BaseChange.polynomialChart ℂ K σ
local notation "m" => ConicContraction.morphism ℂ K σ false
local notation "e" => GeneralFibreGlobal.zeroFibreIso ℂ K σ hσ
local notation "J" => componentMorphism K


/-- The two absolute projective lines give the required rational tail. -/
def bubble : Bubble (value (0 : K) ≫ H false) (m) where
  main := (absolute σ).hom ≫ leg σ hσ false
  tail := leg σ hσ true
  closed_main := by
    let := componentMorphism_isClosedImmersion K false
    unfold leg
    infer_instance
  closed_tail := by
    let := componentMorphism_isClosedImmersion K true
    unfold leg
    infer_instance
  section_eq := by rw [Category.assoc,main_projection,Iso.hom_inv_id]
  tail_eq := tail_projection σ hσ
  meet := by
    have he : (value (0 : K) ≫ H false) ≫ (absolute σ).hom = o₀ := by
      rw [← affineZero_eq_origin]
      simpa only [points, labelled] using absolute_points (I := Unit) σ (fun _ => 0) (some ())
    apply (global_isPullback K).of_iso (Iso.refl _) (absolute σ).symm (Iso.refl _) (e).symm
    · rw [← he]
      simp
    · simp
    · simp [leg]
    simp [leg]
  cover := by
    apply Set.eq_univ_of_forall
    intro x
    have hu := (componentMorphism_cover K).symm.le (Set.mem_univ ((e).hom x))
    have hf : (e).inv ((e).hom x) = x := congrArg (fun a => a x) (e).hom_inv_id
    rcases hu with ⟨z,hz⟩ | ⟨z,hz⟩
    · left
      obtain ⟨t,rfl⟩ := (absolute σ).hom.surjective z
      exact ⟨t,(congrArg (e).inv hz).trans hf⟩
    exact Or.inr ⟨z,(congrArg (e).inv hz).trans hf⟩

end Exceptional

end WP.AlgebraicGeometry.MarkedCurves.SepTree
