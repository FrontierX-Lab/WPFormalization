import Papers.WP.Proof.External.Classical.ActualModuleKernelFromSections
import Papers.WP.Proof.AlgebraicGeometry.AffineDerivedH1Vanishing
import Papers.WP.Proof.Geometry.LocallyFreeModuleHomSheaf

/-!
# The internal Hom preserves the original sheaf kernel

The proof works for any first argument, before a local frame is chosen.
It applies the kernel universal property on every over-site.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.ModuleHomSheaf

namespace WP.NefFoundations.NativeCuts

variable {X : Scheme.{0}} (L : X.Modules) {A B C : X.Modules}

private theorem over_zero {f : A ⟶ B} {g : B ⟶ C} (w : f ≫ g = 0) (U : X.Opens) :
    f.over U ≫ g.over U = 0 := by
  rw [← (SheafOfModules.overFunctor X.ringCatSheaf U).map_comp f g, w]
  rfl

/-- Restriction of an actual exact sequence to the over-site preserves
the kernel. -/
def overKernel (S : ShortComplex X.Modules) (h : S.ShortExact) (U : X.Opens) :
    IsLimit (KernelFork.ofι (S.f.over U) (over_zero S.zero U)) := by
  let T := schemeModuleUnderlyingAbComplex S
  let ht := shortExact_schemeModuleUnderlyingAb S h
  let : Mono T.f := ht.mono_f
  apply sectionKernel
  · intro V
    exact app_injective T.f V.unop.left
  · intro V y hy
    exact exists_kernel_section T ht V.unop.left y hy

/-- Twisting by the dual of L, on morphisms. -/
def twistMap (f : A ⟶ B) : homSheaf X L A ⟶ homSheaf X L B :=
  mapHom X L A (𝟙 L) f

theorem twistMap_app (f : A ⟶ B) (U : X.Opens) (t : HomSection X L A U) :
    Scheme.Modules.Hom.app (twistMap L f) U t = t ≫ f.over U := by
  change (𝟙 L : L ⟶ L).over U ≫ t ≫ f.over U = _
  exact Category.id_comp _

theorem twistMap_zero {f : A ⟶ B} {g : B ⟶ C} (w : f ≫ g = 0) :
    twistMap L f ≫ twistMap L g = 0 := by
  ext U t
  change Scheme.Modules.Hom.app (twistMap L g) U
    (Scheme.Modules.Hom.app (twistMap L f) U t) = (0 : HomSection X L C U)
  rw [twistMap_app, twistMap_app, Category.assoc, over_zero w, comp_zero]

/-- Pointwise lifts through the restricted kernel define the original
ambient kernel after taking the sheaf of local homomorphisms. -/
def internalHomKernel (S : ShortComplex X.Modules) (h : S.ShortExact) :
    IsLimit (KernelFork.ofι (twistMap L S.f) (twistMap_zero L S.zero)) := by
  apply sectionKernel
  · intro U a b he
    let W := U.unop
    let : Mono (S.f.over W) := mono_of_isLimit_fork (overKernel S h W)
    change Scheme.Modules.Hom.app (twistMap L S.f) W a =
      Scheme.Modules.Hom.app (twistMap L S.f) W b at he
    rw [twistMap_app, twistMap_app] at he
    exact (cancel_mono (S.f.over W)).mp he
  · intro U t ht
    let W := U.unop
    change Scheme.Modules.Hom.app (twistMap L S.g) W t = (0 : HomSection X L S.X₃ W) at ht
    rw [twistMap_app] at ht
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (overKernel S h W) t ht
    exact ⟨l, (twistMap_app L S.f W l).trans hl⟩

end WP.NefFoundations.NativeCuts
