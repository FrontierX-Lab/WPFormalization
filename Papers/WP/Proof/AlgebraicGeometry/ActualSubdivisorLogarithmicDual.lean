import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLineDualVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedImmersionRange

/-! A local test for nonvanishing of the restriction of a logarithmic
dual section to the twist by a smaller reduced divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y Z : Scheme.{0}}

private theorem smaller_ideal (v : Y ⟶ X) (d : Z ⟶ X) [IsReduced Y]
    [IsClosedImmersion v] [IsClosedImmersion d]
    (h : Set.range v ⊆ Set.range d) :
    ∃ f : ideal d ⟶ ideal v, f ≫ inclusion v = inclusion d := by
  obtain ⟨a, rfl⟩ := reducedClosedImmersion_exists_lift_of_range_subset v d h
  have hz : inclusion d ≫ WP.Geometry.SectionConormal.evaluation (a ≫ d) = 0 := by
    apply Scheme.Modules.hom_ext
    intro U
    ext u
    change (a ≫ d).app U ((inclusion d).app U u) = 0
    have h' := congrArg (fun t : ideal d ⟶ (Scheme.Modules.pushforward d).obj (unit Z) =>
      t.app U u) (inclusion_evaluation d)
    change d.app U ((inclusion d).app U u) = 0 at h'
    rw [Scheme.Hom.comp_app, CommRingCat.comp_apply, h', map_zero]
  exact ⟨kernel.lift _ _ hz, kernel.lift_ι _ _ _⟩

private abbrev frameUnit (U : X.Opens) := SheafOfModules.unit (X.ringCatSheaf.over U)

set_option maxHeartbeats 1400000 in
-- Read the map on the open where both the source and target have frames.
private theorem homRestriction_ne_zero (M : X.Modules) {I J : X.Modules}
    (f : J ⟶ I) [Mono f] (W : X.Opens) [Nontrivial Γ(X, W)]
    (b : J.over W ≅ frameUnit W) (a : I.over W ≅ M.over W) :
    mapHom X I M f (𝟙 M) ≠ 0 := by
  intro h
  have he := congrArg (fun t : homSheaf X I M ⟶ homSheaf X J M => t.app W a.hom) h
  change f.over W ≫ a.hom ≫ 𝟙 _ = 0 at he
  rw [Category.comp_id] at he
  have hf : f.over W = 0 := (cancel_mono a.hom).mp (he.trans (zero_comp).symm)
  let R := actualOpenFrameSections b le_rfl
  let u := R.symm 1
  have hinj := (ModuleCat.mono_iff_injective ((sections W).map f)).mp inferInstance
  have hu : u = 0 := by
    apply hinj
    rw [map_zero]
    exact congrArg (fun t : J.over W ⟶ I.over W =>
      t.val.app (op (Over.mk (𝟙 W))) u) hf
  have h1 : R u = 1 := R.apply_symm_apply _
  rw [hu, map_zero] at h1
  exact zero_ne_one h1

/-- If the twist by a larger reduced divisor is trivial, then the
twist by the original divisor has a nonzero homomorphism to the unit. -/
theorem actualSubdivisorLogarithmicDual_not_subsingleton
    (v : Y ⟶ X) (d : Z ⟶ X) [IsReduced Y]
    [IsClosedImmersion v] [IsClosedImmersion d]
    (h : Set.range v ⊆ Set.range d) (M : X.Modules)
    (e : homSheaf X (ideal d) M ≅ unit X)
    (W : X.Opens) [Nontrivial Γ(X, W)]
    (b : (ideal d).over W ≅ frameUnit W) (a : (ideal v).over W ≅ M.over W) :
    ¬ Subsingleton (homSheaf X (ideal v) M ⟶ unit X) := by
  obtain ⟨f, hf⟩ := smaller_ideal v d h
  let _ : Mono f := mono_of_mono_fac hf
  intro hs
  have hz := hs.elim (mapHom X _ M f (𝟙 M) ≫ e.hom) 0
  exact homRestriction_ne_zero M f W b a ((cancel_mono e.hom).mp (hz.trans (zero_comp).symm))

end WP.AlgebraicGeometry.MarkedCurves
