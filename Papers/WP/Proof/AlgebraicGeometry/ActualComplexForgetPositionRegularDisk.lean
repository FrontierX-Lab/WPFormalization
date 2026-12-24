import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionImmersion

/-! Every regular disk in a smooth forgetful fibre sees the moving point to first order. -/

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

namespace Fibre.Position

theorem span_kernel (he : e = d + 1) (p : Model e →L[ℂ] Model d) (hp : Function.Surjective p)
    (f : Model 1 →L[ℂ] Model e) (hf : f ≠ 0) (h : ∀ v, p (f v) = 0)
    (u : Model e) (hu : p u = 0) : ∃ v, f v = u := by
  have hd : Module.finrank ℂ (LinearMap.ker p.toLinearMap) = 1 := by
    have h₁ := p.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hp,finrank_top] at h₁
    simp only [Model,Module.finrank_pi,Fintype.card_fin] at h₁
    exact Nat.add_left_cancel (h₁.trans he)
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp hf
  let w : LinearMap.ker p.toLinearMap := ⟨f v,h v⟩
  have hw : w ≠ 0 := fun h₀ => hv (congrArg Subtype.val h₀)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' w hw).mp hd ⟨u,hu⟩
  exact ⟨c • v,(map_smul _ _ _).trans (congrArg Subtype.val hc)⟩

end Fibre.Position

namespace Projection

open Fibre

variable (hr : 2 < 2 * g + n) {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P)

theorem arc_motion (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    {C : StableMarkedCurveFamily k g n} [Smooth C.prestable.projection]
    (u : P.curve (F.onIndex i) (F.onChart i z) ⟶ C)
    (f : Model 1 → Model e) (hf : AnalyticAt ℂ f 0) (hf₀ : f 0 = z)
    (hn : fderiv ℂ f 0 ≠ 0) (hc : F.onChart i ∘ f =ᶠ[𝓝 0] fun _ => F.onChart i z)
    (ha : AnalyticPoints ((F i).point ∘ f) 0) :
    ∃ v, Jet.point ha v ≫ F.position i ≠ Jet.base ≫ (F i).point z ≫ F.position i := by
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
  obtain ⟨w,hw,hea,hm⟩ := F.vertical_position hr hY hZ i hz u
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
  exact ⟨v',h'.symm ▸ hm⟩

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
