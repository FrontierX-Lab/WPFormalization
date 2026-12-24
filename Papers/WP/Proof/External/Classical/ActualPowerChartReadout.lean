import Papers.WP.Proof.External.Classical.ActualAffineSectionGeneration

/-! Coordinates of the actual twisted sheaf at a single frame. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts


open WP.Geometry.ModuleHomSheaf.LineFrame

variable {T : Scheme.{0}} {L : T.Modules} {U : T.Opens}
    (e : (lineDual L).over U ≅ (unit T).over U)

local notation "P" => powerStep L
local notation "N" => lineStep L

/-- One step in the coordinates given by the local denominator. -/
def chartStep (A : T.Modules) : Γ((N).obj A, U) ≃ₗ[Γ(T, U)] Γ(A, U) :=
  frameCoefficientEquiv T (lineDual L) A e le_rfl

theorem chartStep_apply (A : T.Modules) (z : HomSection T (lineDual L) A U) :
    chartStep e A z = unitSectionEquiv T A U (e.inv ≫ z) := by
  change unitSectionEquiv T A U (restrict T _ _ le_rfl e.inv ≫ z) = _
  exact congrArg (fun t => unitSectionEquiv T A U (t ≫ z))
    (restrict_self T (unit T) (lineDual L) U e.inv)

/-- Repeated evaluation along the same generator of the inverse line. -/
def chartPower (A : T.Modules) (n : ℕ) :
    Γ((P n).obj A, U) ≃ₗ[Γ(T, U)] Γ(A, U) := by
  induction n generalizing A with
  | zero => exact LinearEquiv.refl _ _
  | succ n ih => exact (ih ((N).obj A)).trans (chartStep e A)

theorem chartPower_natural {A B : T.Modules} (f : A ⟶ B) (n : ℕ) (z : Γ((P n).obj A, U)) :
    chartPower e B n (Scheme.Modules.Hom.app ((P n).map f) U z) =
      Scheme.Modules.Hom.app f U (chartPower e A n z) := by
  induction n generalizing A B with
  | zero => rfl
  | succ n ih =>
    change chartStep e B (chartPower e ((N).obj B) n
      (Scheme.Modules.Hom.app ((P n).map ((N).map f)) U z)) =
      Scheme.Modules.Hom.app f U (chartStep e A (chartPower e ((N).obj A) n z))
    refine (congrArg (chartStep e B) (ih ((N).map f) z)).trans ?_
    let x := chartPower e ((N).obj A) n z
    change chartStep e B (Scheme.Modules.Hom.app (twistMap (lineDual L) f) U x) = _
    refine (congrArg (chartStep e B) (twistMap_app _ f U x)).trans ?_
    refine (chartStep_apply e B (x ≫ f.over U)).trans ?_
    exact (congrArg (Scheme.Modules.Hom.app f U) (chartStep_apply e A x)).symm

/-- The restriction of a global section in the chosen chart. -/
def chartValue (A : T.Modules) (n : ℕ) : Γ((P n).obj A, ⊤) →+ Γ(A, U) :=
  (chartPower e A n).toLinearMap.toAddMonoidHom.comp
    (((P n).obj A).presheaf.map (homOfLE le_top).op).hom

theorem chartValue_map {A B : T.Modules} (f : A ⟶ B) (n : ℕ) (x : Γ((P n).obj A, ⊤)) :
    chartValue e B n (Scheme.Modules.Hom.app ((P n).map f) ⊤ x) =
      Scheme.Modules.Hom.app f U (chartValue e A n x) := by
  unfold chartValue
  refine Eq.trans ?_ (chartPower_natural e f n _)
  exact congrArg (chartPower e B n)
    (PresheafOfModules.naturality_apply ((P n).map f).val
      (homOfLE (show U ≤ ⊤ from le_top)).op x).symm

end WP.NefFoundations.NativeCuts
