import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionRegularDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshTest

/-! A regular disk realizes every vertical jet, including one moving a colliding mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Projection

open Fibre Tail

variable (hr : 2 < 2 * g + n) {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P)

theorem arc_lift (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    {C : StableMarkedCurveFamily k g n} [Smooth C.prestable.projection]
    (u : P.curve (F.onIndex i) (F.onChart i z) ⟶ C)
    (f : Model 1 → Model e) (hf : AnalyticAt ℂ f 0) (hf₀ : f 0 = z)
    (hn : fderiv ℂ f 0 ≠ 0) (hc : F.onChart i ∘ f =ᶠ[𝓝 0] fun _ => F.onChart i z)
    (ha : AnalyticPoints ((F i).point ∘ f) 0)
    (w : Jet.D ⟶ (F i).chart.W) (hw : Jet.red ≫ w = (F i).point z)
    (hea : w ≫ (F i).chart.span.right = Jet.base ≫
      (P (F.onIndex i)).coordinates.point (F.onChart i z)) :
    ∃ v, Jet.point ha v = w := by
  have hs : Smooth (P.curve (F.onIndex i) (F.onChart i z)).prestable.projection := by
    rw [← u.hom_over]
    infer_instance
  have hd := F.rank_smooth hr hY hZ i hz hs
  let L := (F i).chart.span
  let A := (Q i).coordinates
  let B := (P (F.onIndex i)).coordinates
  let p := L.left ≫ A.projection
  let q := L.right ≫ B.projection
  let _ : Etale p := by
    let _ : Etale L.left := (F i).chart.etale
    let _ : Etale A.projection := A.etale
    unfold p
    infer_instance
  have hb : w ≫ p ≫ scalar e = Jet.base := by
    rw [show p = _ from rfl,Category.assoc,A.base]
    have hc : L.left ≫ (Q.family i).ground = L.right ≫ (P.family (F.onIndex i)).ground :=
      L.comm
    change w ≫ L.left ≫ (Q.family i).ground = Jet.base
    rw [hc,← Category.assoc,show w ≫ L.right = _ from hea,Category.assoc]
    exact (congrArg (Jet.base ≫ ·) (B.ground_eq (F.mapsChart i hz))).trans
      (Category.comp_id _)
  have hep : ∀ᶠ x in 𝓝 z, (F i).point x ≫ p = param x := by
    filter_upwards [A.isOpen.mem_nhds hz] with x hx
    rw [show p = _ from rfl,← Category.assoc,(F i).left x hx,A.section_eq x hx]
  have heq : ∀ᶠ x in 𝓝 z, (F i).point x ≫ q = param (F.onChart i x) := by
    filter_upwards [A.isOpen.mem_nhds hz] with x hx
    rw [show q = _ from rfl,← Category.assoc,(F i).right x hx]
    exact B.section_eq _ (F.mapsChart i hx)
  have hew : w ≫ q = Jet.base ≫ param (F.onChart i z) := by
    rw [show q = _ from rfl,← Category.assoc,show w ≫ L.right = _ from hea,Category.assoc]
    exact congrArg (Jet.base ≫ ·) (B.section_eq _ (F.mapsChart i hz))
  let H := (F i).regular z hz
  obtain ⟨v,hv⟩ := Jet.exhaustive H p hep w hw hb
  subst w
  have hv := Jet.zero_direction H v q (F.onChart i) heq
    (F.analytic i z hz).differentiableAt hew
  have h₁ := hc.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (show DifferentiableAt ℂ (F.onChart i) (f 0) by
    rw [hf₀]
    exact (F.analytic i z hz).differentiableAt) hf.differentiableAt,
    hf₀,fderiv_const_apply] at h₁
  obtain ⟨v',hv'⟩ := Position.span_kernel he _ hd _ hn (fun w => DFunLike.congr_fun h₁ w) _ hv
  have h' := Jet.push ha H (𝟙 _) f hf.differentiableAt hf₀
    (Eventually.of_forall fun w => Category.comp_id _) v'
  rw [Category.comp_id,hv'] at h'
  exact ⟨v',h'⟩

set_option maxHeartbeats 1000000 in
-- Instantiating the reduced comparison on the same first jet.
theorem arc_fresh (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    {C : StableMarkedCurveFamily k g n} [Smooth C.prestable.projection]
    (u : P.curve (F.onIndex i) (F.onChart i z) ⟶ C)
    (f : Model 1 → Model e) (hf : AnalyticAt ℂ f 0) (hf₀ : f 0 = z)
    (hn : fderiv ℂ f 0 ≠ 0) (hc : F.onChart i ∘ f =ᶠ[𝓝 0] fun _ => F.onChart i z)
    (ha : AnalyticPoints ((F i).point ∘ f) 0)
    (t : Fin n) (h : (F.fixed i hz u).point = C.prestable.marks t) :
    letI := reduced_piece Q i
    ∃ v, ¬ Vertical.critical (drop hr (Q.family i)) (Jet.point ha v ≫ (F i).chart.span.left) := by
  let _ := reduced_piece Q i
  obtain ⟨w,hw,hea,hm⟩ := Jet.fresh_projected hr F hY hZ i hz t u h
  obtain ⟨v,rfl⟩ := F.arc_lift hr he hY hZ i hz u f hf hf₀ hn hc ha w hw hea
  exact ⟨v,hm⟩

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
