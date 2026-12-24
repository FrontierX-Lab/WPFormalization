import Papers.WP.Proof.External.Classical.ActualInternalHomKernel
import Papers.WP.Proof.External.Classical.ActualRestrictionExtensionH1
import Papers.WP.Proof.External.Classical.ActualSurfaceNativeRestrictionTerms
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenFrameCoefficients

/-!
# Exactness of twisting by a dual line on the original scheme

Local unit frames turn each lifting problem for the sheaf of local
homomorphisms into one for the untwisted epimorphism. The kernel
calculation does not need the frame.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves

namespace WP.NefFoundations.NativeCuts

variable {X : Scheme.{0}} {L N M : X.Modules} {U V : X.Opens}

private abbrev unitFrame (L : X.Modules) (U : X.Opens) :=
  L.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)

/-- Evaluate the local homomorphism at the local generator of L. -/
def frameRead (e : unitFrame L U) (N : X.Modules) : HomSection X L N U ≃ Γ(N, U) :=
  (Iso.homCongr e (Iso.refl _)).trans (unitSectionEquiv X N U)

private theorem frameRead_apply (e : unitFrame L U) (t : HomSection X L N U) :
    frameRead e N t = unitSectionEquiv X N U (e.inv ≫ t) := by
  change unitSectionEquiv X N U (e.inv ≫ t ≫ 𝟙 _) = _
  rw [Category.comp_id]

/-- Readout commutes with actual module restriction on each smaller open. -/
theorem frameRead_restrict (h : V ≤ U) (e : unitFrame L U) (t : HomSection X L N U) :
    frameRead (actualOpenFrame_restrict h e) N (restrict X L N h t) =
      N.presheaf.map (homOfLE h).op (frameRead e N t) := by
  rw [frameRead_apply, frameRead_apply, ← unitSectionEquiv_restrict]
  rfl

theorem frameRead_map (e : unitFrame L U) (g : N ⟶ M) (t : HomSection X L N U) :
    frameRead e M (t ≫ g.over U) = Scheme.Modules.Hom.app g U (frameRead e N t) := by
  rw [frameRead_apply, frameRead_apply]
  rfl

variable (L) {ι : Type} (O : ι → X.Opens) (hO : iSup O = ⊤)
    (B : ∀ j, unitFrame L (O j))

include hO B in
/-- Local lifts of a map into the quotient are obtained by shrinking
within a frame containing the given point. -/
theorem twistMap_epi (S : ShortComplex X.Modules) (h : S.ShortExact) :
    Epi (twistMap L S.g) := by
  let T := schemeModuleUnderlyingAbComplex S
  let ht := shortExact_schemeModuleUnderlyingAb S h
  let : Epi T.g := ht.epi_g
  let A := SheafOfModules.toSheaf X.ringCatSheaf
  apply Functor.epi_of_epi_map A
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi (A.map (twistMap L S.g))).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U t x hx
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hO.ge (Opens.mem_top x))
  let W := U ⊓ O j
  let e := actualOpenFrame_restrict (show W ≤ O j from inf_le_right) (B j)
  let a := restrict X L S.X₃ (show W ≤ U from inf_le_left) t
  obtain ⟨V, hv, hxv, y, hy⟩ := local_lift_at T.g W (frameRead e S.X₃ a)
    (show x ∈ W from ⟨hx, hj⟩)
  let d := actualOpenFrame_restrict hv e
  let v := (frameRead d S.X₂).symm y
  refine ⟨V, hv.trans inf_le_left, ⟨v, ?_⟩, hxv⟩
  change Scheme.Modules.Hom.app (twistMap L S.g) V v = restrict X L S.X₃ hv a
  rw [twistMap_app]
  apply (frameRead d S.X₃).injective
  rw [frameRead_map, show frameRead d S.X₂ v = y from (frameRead d S.X₂).apply_symm_apply _,
    frameRead_restrict]
  exact hy

include hO B in
/-- Twisting preserves short exactness, with the actual induced arrows. -/
theorem twistMap_shortExact (S : ShortComplex X.Modules) (h : S.ShortExact) :
    (ShortComplex.mk (twistMap L S.f) (twistMap L S.g) (twistMap_zero L S.zero)).ShortExact := by
  let H := internalHomKernel L S h
  exact { exact := ShortComplex.exact_of_f_is_kernel _ H
          mono_f := mono_of_isLimit_fork H
          epi_g := twistMap_epi L O hO B S h }

include hO B in
/-- Move a geometric restriction sequence through an arbitrary line twist. -/
theorem RestrictionSequence.twist {A C D : X.Modules} (seq : RestrictionSequence A C D) :
    RestrictionSequence (homSheaf X L A) (homSheaf X L C) (homSheaf X L D) := by
  obtain ⟨f, g, w, h⟩ := seq
  exact ⟨twistMap L f, twistMap L g, twistMap_zero L w,
    twistMap_shortExact L O hO B (ShortComplex.mk f g w) h⟩

end WP.NefFoundations.NativeCuts
