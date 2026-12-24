import Papers.WP.Proof.External.Classical.ActualMixedCutNativeDuality
import Papers.WP.Proof.AlgebraicGeometry.ActualSingleFrameCoefficientDetection

/-! Nonzero sections of a line give monomorphisms over an integral scheme. -/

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

variable {Y X : Scheme.{0}} (N : Y.Modules) {ι : Type} (W : ι → Y.Opens)
    (hw : iSup W = ⊤)
    (e : ∀ j, N.over (W j) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (W j)))

include hw e in
private theorem integral_section_injective [IsIntegral Y] [IsNoetherian Y]
    (s : unit Y ⟶ N) (hs : s ≠ 0) (V : Y.Opens) :
    Function.Injective (Scheme.Modules.Hom.app s V) := by
  intro t u htu
  let D := (SheafOfModules.toSheaf Y.ringCatSheaf).obj (unit Y)
  apply TopCat.Presheaf.IsSheaf.section_ext D.property (U := op V)
  intro y hy
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hw.symm ▸ Opens.mem_top y)
  let U := V ⊓ W j
  let _ : Nonempty U := ⟨⟨y, hy, hj⟩⟩
  let h : U ≤ V := inf_le_left
  let f := (homOfLE h).op
  let a := Iso.refl ((unit Y).over U)
  let b := actualOpenFrame_restrict (show U ≤ W j from inf_le_right) (e j)
  let E := actualOpenFrameSections b (le_refl U)
  let c := E (Scheme.Modules.Hom.app s U (1 : Γ(Y, U)))
  have hc : c ≠ 0 := by
    intro hz
    apply hs
    exact actualSingleFrameMorphism_eq_zero_of_coefficient_zero U
      (U.isOpen.dense ⟨y, hy, hj⟩) a b W hw
      (fun i => (actualOpenFrame_pullbackIso (Iso.refl ((unit Y).over (W i)))).symm)
      (fun i => (actualOpenFrame_pullbackIso (e i)).symm) s hz
  have he (r : Γ(Y, U)) : E (Scheme.Modules.Hom.app s U r) = r * c := by
    let l := (s.val.app (op U)).hom
    have hh : (show Γ(unit Y, U) from r) = r • (show Γ(unit Y, U) from (1 : Γ(Y, U))) :=
      (mul_one r).symm
    exact (congrArg E ((congrArg l hh).trans (l.map_smul _ _))).trans (E.map_smul _ _)
  refine ⟨U, h, ⟨hy, hj⟩, ?_⟩
  change Y.presheaf.map f t = Y.presheaf.map f u
  apply mul_right_cancel₀ hc
  rw [← he, ← he]
  apply congrArg E
  refine (PresheafOfModules.naturality_apply s.val f t).trans ?_
  refine Eq.trans ?_ (PresheafOfModules.naturality_apply s.val f u).symm
  exact congrArg (fun z => N.val.map f z) htu

include hw e in
/-- A nonzero section of a framed line on the integral curve is a monomorphism.
The proof reads its coefficient on each nonempty intersection in the cover. -/
theorem integral_section_mono [IsIntegral Y] [IsNoetherian Y]
    (s : unit Y ⟶ N) (hs : s ≠ 0) : Mono s := by
  constructor
  intro A f g h
  apply schemeHom_ext_apply
  intro V z
  apply integral_section_injective N W hw e s hs V
  rw [← schemeHom_comp_apply, h, schemeHom_comp_apply]

end WP.NefFoundations.NativeCuts
