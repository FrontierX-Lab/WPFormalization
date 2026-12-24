import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTransverseDisk

/-! Regular disks through a submersion point and coordinates on the old fibre. -/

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

namespace Fibre

open Tail SepTree.Cutting

namespace Position

open Jet (D red)

theorem coordinate (C : StableMarkedCurveFamily k g n) [Smooth C.prestable.projection]
    (a : Point C.prestable.curve) (ha : a ≫ C.prestable.projection = 𝟙 _) :
    ∃ (U : Scheme.{0}) (_ : IsAffine U) (l : U ⟶ C.prestable.curve) (_ : IsOpenImmersion l)
      (A : LocalChart (l ≫ C.prestable.projection) 1) (w : Model 1),
      w ∈ A.domain ∧ A.point w ≫ l = a := by
  have _ : Smooth (𝟙 _ ≫ C.prestable.projection) := by rw [Category.id_comp]; infer_instance
  have hd := RationalGluing.smooth_open_dimension C (𝟙 _)
  rw [Category.id_comp] at hd
  obtain ⟨U,hU,l,hl,p,hp,v,hv,hb⟩ := smooth_coordinate (d := 1) C.prestable.projection a
  have he : v ≫ l ≫ C.prestable.projection = 𝟙 _ := by rw [← Category.assoc,hv,ha]
  obtain ⟨A,_,hw,hw'⟩ := LocalChart.exists_at hb he
  exact ⟨U,hU,l,hl,A,A.read v,hw,by rw [hw',hv]⟩

theorem regular {f : ℂ → Model e} {r : Model e → ℂ}
    (hf : AnalyticAt ℂ f 0) (hr : AnalyticAt ℂ r (f 0))
    (h : r ∘ f =ᶠ[𝓝 0] id) : deriv f 0 ≠ 0 := by
  intro h₀
  have he := DFunLike.congr_fun (h.fderiv_eq (𝕜 := ℂ)) 1
  rw [fderiv_comp _ hr.differentiableAt hf.differentiableAt,fderiv_id,
    ContinuousLinearMap.comp_apply,fderiv_apply_one_eq_deriv,h₀,map_zero] at he
  exact zero_ne_one he

theorem disk (he : e = d + 1) {p : Model e → Model d} {z : Model e}
    (hp : AnalyticAt ℂ p z) (hs : Function.Surjective (fderiv ℂ p z)) :
    ∃ (f : ℂ → Model e) (r : Model e → ℂ), AnalyticAt ℂ f 0 ∧ f 0 = z ∧
      deriv f 0 ≠ 0 ∧ p ∘ f =ᶠ[𝓝 0] (fun _ => p z) ∧ AnalyticAt ℂ r z ∧ r z = 0 ∧
      r ∘ f =ᶠ[𝓝 0] id ∧ ∀ᶠ y in 𝓝 z, p y = p z → f (r y) = y := by
  let L := (fderiv ℂ p z).toLinearMap
  have hd : Module.finrank ℂ (LinearMap.ker L) = 1 := by
    have h₁ := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top] at h₁
    simp only [Model,Module.finrank_pi,Fintype.card_fin] at h₁
    exact Nat.add_left_cancel (h₁.trans he)
  let _ : Nontrivial (LinearMap.ker L) := Module.nontrivial_of_finrank_pos (by omega : 0 <
    Module.finrank ℂ (LinearMap.ker L))
  obtain ⟨v,hv⟩ := exists_ne (0 : LinearMap.ker L)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show (v.val : Model e) ≠ 0 from fun h => hv (Subtype.ext h))
  let a : Model e →L[ℂ] ℂ := ContinuousLinearMap.proj i
  let r := fun y => a y - a z
  have hr : AnalyticAt ℂ r z := (a.analyticAt _).sub analyticAt_const
  have hr₀ : r z = 0 := sub_self _
  have hn : fderiv ℂ r z v.val ≠ 0 := by
    rw [(a.hasFDerivAt.sub_const (a z)).fderiv]
    exact hi
  obtain ⟨f,_,hf,hf₀,_,hc,hi',h⟩ := Transverse.disk he hp hr hr₀ hs v.val v.property hn
    (Filter.univ_mem : Set.univ ∈ 𝓝 z)
  exact ⟨f,r,hf,hf₀,regular hf (hf₀.symm ▸ hr) hi',hc,hr,hr₀,hi',h⟩

end Position


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
