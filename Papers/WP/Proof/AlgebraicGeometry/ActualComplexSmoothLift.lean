import Papers.WP.Proof.AlgebraicGeometry.ActualComplexStandardSmoothLift

/-! Analytic lifts through a prescribed complex point of a smooth morphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

open Filter
open scoped _root_.Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {S T : Scheme.{0}} {x : E}

theorem smooth_lift [CompleteSpace E] [IsAffine S] (f : T ⟶ S) [Smooth f]
    {a : E → Point S} (ha : AnalyticPoints a x) {t : Point T} (ht : t ≫ f = a x) :
    ∃ b : E → Point T, b x = t ∧ (∀ᶠ z in 𝓝 x, b z ≫ f = a z) ∧ AnalyticPoints b x := by
  obtain ⟨U,hU,V,hV,hx,h,hs⟩ := Smooth.exists_isStandardSmooth f (t (IsLocalRing.closedPoint ℂ))
  obtain ⟨v,hv⟩ := lift_affine_open (s := t) hV hx
  let φ := f.appLE U V h
  let u := v ≫ Spec.map φ
  have hu : u ≫ hU.fromSpec = a x := by
    rw [show u = v ≫ Spec.map φ from rfl, Category.assoc, hU.SpecMap_appLE_fromSpec f hV h,
      ← Category.assoc,hv,ht]
  obtain ⟨c,hc⟩ := affine_lift hU.fromSpec ha hu
  let α := fun z => (Spec.preimage (c z)).hom
  have hr : RegularNear α x := by
    have he (z : E) (r : Γ(S, U)) : α z r =
        complexPointEval (c z) ((Scheme.ΓSpecIso Γ(S, U)).inv.hom r) := by
      have h' := Scheme.ΓSpecIso_inv_naturality (Spec.preimage (c z))
      rw [Spec.map_preimage] at h'
      have he' : (Scheme.ΓSpecIso Γ(S, U)).inv ≫
          (c z).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom = Spec.preimage (c z) := by
        rw [← Category.assoc, ← h', Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact (ConcreteCategory.congr_hom he' r).symm
    filter_upwards [show RegularNear _ x from hc.analytic] with y hy
    intro r
    simp only [he]
    exact hy _
  have hw : (Spec.preimage v).hom.comp φ.hom = α x := by
    dsimp only [α]
    rw [hc.at_center, show u = v ≫ Spec.map φ from rfl, Spec.preimage_comp, Spec.preimage_map]
    rfl
  obtain ⟨b,hb,hp,ha'⟩ := SmoothLift.standard hs hr hw
  let d := fun z => Spec.map (CommRingCat.ofHom (b z))
  refine ⟨fun z => d z ≫ hV.fromSpec, ?_, ?_, ?_⟩
  · dsimp only [d]
    rw [hb]
    exact (congrArg (· ≫ hV.fromSpec) (Spec.map_preimage v)).trans hv
  · filter_upwards [hp,hc.projects] with z hz hz'
    have he : d z ≫ Spec.map φ = c z := by
      rw [show d z = _ from rfl, ← Spec.map_comp, show φ ≫ CommRingCat.ofHom (b z) =
        Spec.preimage (c z) from CommRingCat.hom_ext hz, Spec.map_preimage]
    rw [Category.assoc, ← hU.SpecMap_appLE_fromSpec f hV h, ← Category.assoc, he,hz']
  · apply AnalyticPoints.comp (a := d)
    filter_upwards [ha'] with y hy
    intro r
    simp only [complexPointEval, d, Scheme.ΓSpecIso_naturality]
    exact hy _


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
