import Papers.WP.Proof.AlgebraicGeometry.ActualOneMarkedAffineAction
import Papers.WP.Proof.AlgebraicGeometry.ActualOneMarkedIdentityPull

/-! Read the original normalized frame on a geometric point compared via a marked cubic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open WeierstrassProjective
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))
open WP.Geometry.GlobalConormal WP.Geometry.SectionConormal.Comparison
open scoped TensorProduct
local notation:max "aff " R:max => Spec (CommRingCat.of R)

open ComplexEtale

theorem restrict_frame {S U : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g n) (i : Fin n)
    (u : U ⟶ F.prestable.curve) [IsOpenImmersion u] (t : S ⟶ U)
    (h : t ≫ u = F.prestable.marks i) (h' : t ≫ u = 𝟙 S ≫ F.prestable.marks i)
    (e : conormal t ≅ unit S) :
    (framePullback (𝟙 S) (stableMarkedCotangent_openChartIso F i u t h ≪≫ e).symm).hom ≫
      conormalMap (F.prestable.marks i) t u (𝟙 S) h' = e.inv := by
  rw [frame_id, Category.assoc]
  let a := stableMarkedCotangent_openChartIso F i u t h
  change (a ≪≫ e).inv ≫ a.hom = e.inv
  rw [Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem restrict_then_apply {S U T V : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g n) (i : Fin n)
    (u : U ⟶ F.prestable.curve) [IsOpenImmersion u] (t : S ⟶ U)
    (h : t ≫ u = F.prestable.marks i) (e : conormal t ≅ unit S) (τ : T ⟶ V)
    (f : V ⟶ U) (b : T ⟶ S) (hf : τ ≫ f = b ≫ t)
    (w : V ⟶ F.prestable.curve) (hw : f ≫ u = w) (h' : τ ≫ w = b ≫ F.prestable.marks i) :
    (framePullback b (stableMarkedCotangent_openChartIso F i u t h ≪≫ e).symm).hom ≫
      conormalMap (F.prestable.marks i) τ w b h' =
    sectionImage b e.inv ≫ conormalMap t τ f b hf := by
  have h₀ : t ≫ u = 𝟙 S ≫ F.prestable.marks i := h.trans (Category.id_comp _).symm
  have hp := paste_frame_eq (F.prestable.marks i) t τ u (𝟙 S) h₀ f b hf
    (stableMarkedCotangent_openChartIso F i u t h ≪≫ e).symm hw (Category.comp_id b) h'
  rw [restrict_frame] at hp
  exact hp.symm


end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
