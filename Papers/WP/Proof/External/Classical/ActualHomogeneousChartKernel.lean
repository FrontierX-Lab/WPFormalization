import Papers.WP.Proof.External.Classical.ActualDivisorDetectedOnChart

/-! Homogenization passes to the kernel sheaf when the chart detects
sections of the quotient. Only left exactness in degree zero is used. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


variable (q : W ⟶ Spec (CommRingCat.of K))
    (e : (lineDual P).over U ≅ (unit W).over U)

def ChartFull (F : W.Modules) : Prop :=
  ∀ z : Γ(F, U), ∃ (n : ℕ) (w : globalSpace q ((powerStep P n).obj F)),
    readSection q e F n w = z

theorem chart_full_unit (s : lineDual P ⟶ unit W) (hs : s.over U = e.hom)
    (hg : Subring.closure (Set.range (chartRatio e)) = ⊤) : ChartFull q e (unit W) := by
  intro z
  obtain ⟨n, w, hw⟩ := homogenize_chart e s hs hg z
  obtain ⟨v, rfl⟩ := (nativeSections q _).surjective w
  exact ⟨n, v, hw⟩

variable {q e}

theorem ChartFull.local_lifts (h : ChartFull q e F) (g : F ⟶ G)
    (hg : Function.Surjective (Scheme.Modules.Hom.app g U)) : ChartLifts e g := by
  intro z
  obtain ⟨u, rfl⟩ := hg z
  obtain ⟨n, w, hw⟩ := h u
  exact ⟨n, nativeSections q _ w, congrArg (Scheme.Modules.Hom.app g U) hw⟩

theorem ChartFull.iso (h : ChartFull q e F) (a : H ≅ F) : ChartFull q e H := by
  intro z
  obtain ⟨n, w, hw⟩ := h (Scheme.Modules.Hom.app a.hom U z)
  refine ⟨n, nativeMap q ((powerStep P n).map a.inv) 0 w, ?_⟩
  rw [readSection_map, hw, ← schemeHom_comp_apply, a.hom_inv_id]
  rfl

theorem ChartFull.kernel (h : ChartFull q e F) (hp : HasUnitFrames P)
    (hs : RestrictionSequence H F G) (hd : Detects U G) : ChartFull q e H := by
  obtain ⟨f, g, z, hz⟩ := hs
  obtain ⟨O, ho, _, ⟨u⟩⟩ := hp.affine_cover
  let _ := hz.mono_f
  intro r
  obtain ⟨n, w, hw⟩ := h (Scheme.Modules.Hom.app f U r)
  have he : nativeMap q ((powerStep P n).map g) 0 w = 0 := by
    apply readSection_injective q e hd n
    rw [readSection_map, hw, ← schemeHom_comp_apply, z]
    unfold readSection
    rw [map_zero, map_zero]
    rfl
  have hx := nativeMap_exact q _
    (powerStep_shortExact P O ho u n (ShortComplex.mk f g z) hz) 0
  obtain ⟨v, hv⟩ := (hx w).mp he
  refine ⟨n, v, ?_⟩
  apply app_injective ((SheafOfModules.toSheaf W.ringCatSheaf).map f) U
  exact (readSection_map q e f n v).symm.trans
    ((congrArg (readSection q e F n) hv).trans hw)

end GradedSections
end WP.NefFoundations
