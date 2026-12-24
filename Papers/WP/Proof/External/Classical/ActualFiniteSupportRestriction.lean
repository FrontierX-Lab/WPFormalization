import Papers.WP.Proof.External.Classical.ActualFiniteFrameFromChart
import Papers.WP.Proof.External.Classical.ActualFinitePointExhaustion

/-! Any open containing the finite support detects all twisted sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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

variable {K : Type} [Field K] {q : T ⟶ Spec (CommRingCat.of K)}
    (C : SurfacePointCut q)

/-- On the direct image this restriction is the identity on the terminal
scheme, because the inverse image of the open is the whole scheme. -/
theorem finite_support_injective (hc : Set.range C.i ⊆ (U : Set T)) :
    Function.Injective ((pointSheaf C).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) := by
  let X := C.terminal
  let f : (C.i ⁻¹ᵁ U) ⟶ C.i ⁻¹ᵁ (⊤ : T.Opens) := homOfLE (fun _ _ => trivial)
  have hf : IsIso f := by
    let g : (C.i ⁻¹ᵁ (⊤ : T.Opens)) ⟶ C.i ⁻¹ᵁ U :=
      homOfLE (fun z _ => hc ⟨z, rfl⟩)
    exact ⟨g, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact (ConcreteCategory.bijective_of_isIso ((unit X).presheaf.map f.op)).injective

/-- Transport the support statement through the actual global frame. -/
theorem finite_twisted_injective (hc : Set.range C.i ⊆ (U : Set T))
    {A : T.Modules} (d : pointSheaf C ≅ A) :
    Function.Injective (A.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) := by
  intro x y h
  apply app_injective ((SheafOfModules.toSheaf T.ringCatSheaf).map d.inv) ⊤
  apply finite_support_injective C hc
  let f := (homOfLE (show U ≤ ⊤ from le_top)).op
  exact (PresheafOfModules.naturality_apply d.inv.val f x).symm.trans
    ((congrArg (Scheme.Modules.Hom.app d.inv U) h).trans
      (PresheafOfModules.naturality_apply d.inv.val f y))

end WP.NefFoundations.NativeCuts
