import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameReading
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePullbackRatio

/-! Evaluation of frame coefficients on arbitrary smaller opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.Cohomology WP.Geometry.GroundSections
open Filter
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing

open ArbitraryLogarithmic ComplexEtale
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {R : Type} [CommRing R] {g n d : ℕ}
    {G : StableMarkedCurveFamily (pt R) g n}
open Deligne.Coefficients

local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase G
local notation "O" => charts G
variable {i : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase G).size}
    {t : Point G.prestable.curve}

theorem eval_restrict {X : Scheme.{0}} {x : Point X} {U V : X.Opens}
    (h : V ≤ U) (hv : ⊤ ≤ x ⁻¹ᵁ V) (hu : ⊤ ≤ x ⁻¹ᵁ U) (a : Γ(X,U)) :
    actualMarkedOpenEvaluation x V hv (X.presheaf.map (homOfLE h).op a) =
      actualMarkedOpenEvaluation x U hu a := by
  have he : X.presheaf.map (homOfLE h).op ≫ x.appLE V ⊤ hv ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom =
      x.appLE U ⊤ hu ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom := by
    rw [Scheme.Hom.map_appLE_assoc]
  exact ConcreteCategory.congr_hom he a

theorem eval_along {X Y : Scheme.{0}} (f : Y ⟶ X) {x : Point Y} {U : X.Opens} {V : Y.Opens}
    (h : V ≤ f ⁻¹ᵁ U) (hv : ⊤ ≤ x ⁻¹ᵁ V) (hu : ⊤ ≤ (x ≫ f) ⁻¹ᵁ U) (a : Γ(X,U)) :
    actualMarkedOpenEvaluation x V hv (f.appLE U V h a) =
      actualMarkedOpenEvaluation (x ≫ f) U hu a := by
  have he : f.appLE U V h ≫ x.appLE V ⊤ hv ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom =
      (x ≫ f).appLE U ⊤ hu ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom := by
    rw [Scheme.Hom.appLE_comp_appLE_assoc]
  exact ConcreteCategory.congr_hom he a

theorem coord_read {U : G.prestable.curve.Opens} (hi : U ≤ charts G i)
    (ht : ⊤ ≤ t ⁻¹ᵁ U) (v : actualStablePowerPiece G d) :
    actualMarkedOpenEvaluation t U ht (Coefficients.coord (charts G) (A).frame hi v.val) =
      reading G v i t := by
  have h : inFrame G t i := ht.trans (t.preimage_mono hi)
  rw [reading, Forget.Fibre.Patch.reading_eq _ h.inside, ← section_eq G v]
  rw [Coefficients.coord_of]
  exact eval_restrict (le_inf le_top hi) ht h.inside ((readSection G v).val i)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing
