import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLineSectionAtRationalPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedLineMapDetection

/-! The original framed line has at most one independent global section
if it is trivial on a finite surjective pullback with constant functions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X Y : Scheme.{0}} [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) (r : Y ⟶ Spec (CommRingCat.of K))
    (f : Y ⟶ X) [IsFinite f] [Surjective f]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2800000 in
-- The linear section map is the original pullback on actual unit-source morphisms.
/-- A finite surjective pullback detects original framed sections. If
the pulled line is trivial and all functions are constants, their rank is at most one. -/
theorem actualFramedGlobalSections_finrank_le_one_of_trivialFinitePullback
    (hf : f ≫ q = r) (M : X.Modules) {ι : Type} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (frame : ∀ i, unit (U i).toScheme ≅ (Scheme.Modules.pullback (U i).ι).obj M)
    (e : (Scheme.Modules.pullback f).obj M ≅ unit Y)
    (hConst : Function.Bijective (WP.Geometry.GroundSections.constants r)) :
    Module.finrank K (((affineGroundModuleSheafFunctor q).obj M).obj.obj (op ⊤)) ≤ 1 := by
  let ΓM := ((affineGroundModuleSheafFunctor q).obj M).obj.obj (op ⊤)
  let ΓY := ((affineGroundModuleSheafFunctor r).obj (unit Y)).obj.obj (op ⊤)
  have hDiag : f ≫ q = r ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
    exact hf
  let a := actualGroundPullbackSection q r f hDiag M (unit Y) e.hom ⊤
  let L : ΓM →ₗ[K] ΓY :=
    { toFun := a
      map_add' := a.map_add
      map_smul' := fun x u => by
        change a (x • u) = x • a u
        rw [a.map_smulₛₗ, Algebra.algebraMap_self_apply] }
  let c : K ≃ₗ[K] ΓY := actualGroundUnitGlobalSectionsEquivConstants r hConst
  let : Module.Finite K ΓY := Module.Finite.of_surjective c.toLinearMap c.surjective
  have hRank : Module.finrank K ΓY = 1 := c.finrank_eq.symm.trans (Module.finrank_self K)
  have hinj : Function.Injective L := by
    intro u v huv
    let E := actualGlobalUnitSectionEquiv M
    let s := E.symm u
    let t := E.symm v
    have hPull : a (E s) = a (E t) := by
      change L (E (E.symm u)) = L (E (E.symm v))
      rw [E.apply_symm_apply, E.apply_symm_apply]
      exact huv
    have hs := actualGlobalUnitSectionEquiv_pullback q r f hDiag M (unit Y) e.hom s
    have ht := actualGlobalUnitSectionEquiv_pullback q r f hDiag M (unit Y) e.hom t
    have he := (actualGlobalUnitSectionEquiv (unit Y)).injective (hs.trans (hPull.trans ht.symm))
    have hDetect := actualFiniteSurjective_detects_framedModuleMaps f (unit X) M U hU
      (fun i => (unitPullbackIso (U i).ι).symm) frame
    apply E.symm.injective
    apply hDetect
    apply (cancel_mono e.hom).mp
    apply (cancel_epi (unitPullbackIso f).inv).mp
    simpa only [Category.assoc] using he
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq hRank

end WP.AlgebraicGeometry.MarkedCurves
