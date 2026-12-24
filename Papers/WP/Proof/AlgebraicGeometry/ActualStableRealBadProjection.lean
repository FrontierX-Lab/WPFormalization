import Papers.WP.Proof.AlgebraicGeometry.ActualComplexGenericSmoothTest
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedFamilyOpenConditions
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedEtaleCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealSmoothApproximation

/-! The reduced nonsmooth locus projects to the complement of the open of smooth curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.SmoothingDensity

local notation:max "pt " R:max => Spec (CommRingCat.of R)

open Scheme.IdealSheafData WP.Geometry.Prestable

variable {X : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily X g n)
local notation "p" => F.prestable.projection
attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp

def badSet : Closeds F.prestable.curve :=
  ⟨((p).smoothLocus : Set F.prestable.curve)ᶜ, (p).smoothLocus.isOpen.isClosed_compl⟩

abbrev bad := (vanishingIdeal (badSet F)).subscheme

abbrev inc : bad F ⟶ F.prestable.curve := (vanishingIdeal (badSet F)).subschemeι

abbrev projection : bad F ⟶ X := inc F ≫ p

instance reduced : IsReduced (bad F) := vanishingIdeal_subscheme_isReduced _

instance proper : IsProper (projection F) :=
  inferInstanceAs (IsProper (inc F ≫ p))

theorem inc_range : Set.range (inc F) = ((p).smoothLocus : Set F.prestable.curve)ᶜ := by
  rw [inc, range_subschemeι]
  rfl

def good : X.Opens := actualProperFibreContainedOpen p (p).smoothLocus

theorem good_eq : (good F : Set X) = (Set.range (projection F))ᶜ := by
  change (p '' ((p).smoothLocus : Set F.prestable.curve)ᶜ)ᶜ = _
  rw [← inc_range, ← Set.range_comp]
  rfl

theorem good_smooth : Smooth (cartesianStableFamily F (good F).ι).prestable.projection := by
  let t := (good F).ι
  let a := pullback.fst p t
  let b := pullback.snd p t
  have hi : Set.range a ⊆ Set.range (p).smoothLocus.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact (mem_actualProperFibreContainedOpen p (p).smoothLocus _).mp
      (b x).property _ (congrArg (fun f : pullback p t ⟶ X => f x) pullback.condition)
  let j := IsOpenImmersion.lift (p).smoothLocus.ι a hi
  let _ : IsOpenImmersion j := inferInstance
  have h : Smooth (a ≫ p) := by
    rw [← IsOpenImmersion.lift_fac (p).smoothLocus.ι a hi, Category.assoc]
    let _ := smoothLocus_openRestriction_smooth p
    exact inferInstanceAs (Smooth (j ≫ (p).smoothLocus.ι ≫ p))
  have H : IsPullback (𝟙 _) b (a ≫ p) t :=
    IsPullback.of_horiz_isIso_mono ⟨(Category.id_comp _).trans pullback.condition⟩
  exact MorphismProperty.of_isPullback (P := @Smooth) H h

end WP.AlgebraicGeometry.MarkedCurves.SmoothingDensity
