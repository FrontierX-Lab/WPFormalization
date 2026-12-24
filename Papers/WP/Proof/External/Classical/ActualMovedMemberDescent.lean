import Papers.WP.Proof.External.Classical.ActualFiniteCutSectionEstimate

/-! Descent of a nonzero restricted section to an injective multiplication map. -/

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
open WP.Geometry.SectionConormal.Comparison

variable {T Y : Scheme.{0}} (b : Y ⟶ T) (L : T.Modules) {ι : Type}
    (O : ι → T.Opens) (hO : iSup O = ⊤)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (T.ringCatSheaf.over (O i)))

local notation "G" => Scheme.Modules.pushforward b
local notation "P" => Scheme.Modules.pullback b
local notation "N" => lineStep L
local notation "ρ" => WP.Geometry.SectionConormal.evaluation b

private theorem desc_direct_image [IsIntegral Y] [IsNoetherian Y]
    (M : Y.Modules) {κ : Type} (W : κ → Y.Opens) (hw : iSup W = ⊤)
    (e : ∀ j, M.over (W j) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (W j)))
    (f : unit T ⟶ (G).obj M) (hf : f ≠ 0) :
    ∃ g : cutModule b ⟶ (G).obj M, Mono g ∧ ρ ≫ g = f := by
  let x : Γ(M, ⊤) := actualGlobalUnitSectionEquiv ((G).obj M) f
  let s := (actualGlobalUnitSectionEquiv M).symm x
  have hh : ρ ≫ (G).map s = f := by
    apply (actualGlobalUnitSectionEquiv _).injective
    change Scheme.Modules.Hom.app s ⊤ (b.app ⊤ (1 : Γ(T, ⊤))) = x
    rw [map_one]
    exact (actualGlobalUnitSectionEquiv M).apply_symm_apply _
  have hs : s ≠ 0 := by
    intro hz
    apply hf
    rw [← hh, hz, Functor.map_zero, comp_zero]
  let _ := integral_section_mono M W hw e s hs
  let _ : PreservesLimitsOfSize.{0, 0} (G) :=
    (Scheme.Modules.pullbackPushforwardAdjunction b).rightAdjoint_preservesLimits
  exact ⟨(G).map s, inferInstance, hh⟩

include hO F in
/-- A nonzero section of the twisted direct image induces a monomorphism
from the original direct image, with the given section as its generator. -/
theorem moved_desc [IsIntegral Y] [IsNoetherian Y]
    (f : unit T ⟶ (N).obj (cutModule b)) (hf : f ≠ 0) :
    ∃ g : cutModule b ⟶ (N).obj (cutModule b), Mono g ∧ ρ ≫ g = f := by
  let e := homCutModuleIso b (lineDual L) O (lineDualFrame L O F) hO
  let D := lineDual (lineDual L)
  have he : f ≫ e.hom ≠ 0 := by
    intro z
    exact hf ((cancel_mono e.hom).mp (z.trans zero_comp.symm))
  obtain ⟨m, hm, h⟩ := desc_direct_image b ((P).obj D) (fun i => b ⁻¹ᵁ O i)
    (b.iSup_preimage_eq_top hO)
    (fun i => pulledFrame T D (lineDualFrame _ O (lineDualFrame L O F) i) b) _ he
  refine ⟨m ≫ e.inv, inferInstance, ?_⟩
  rw [← Category.assoc, h, Category.assoc, e.hom_inv_id]
  exact Category.comp_id f

end WP.NefFoundations.NativeCuts
