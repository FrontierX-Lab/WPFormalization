import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskExtension

/-! Transverse analytic disks with a smooth extension to the whole plane. -/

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


namespace Transverse

variable {f : Model e → Model d} {r : Model e → ℂ} {z : Model e}

theorem disk (he : e = d + 1)
    (hf : AnalyticAt ℂ f z) (hr : AnalyticAt ℂ r z) (h0 : r z = 0)
    (hs : Function.Surjective (fderiv ℂ f z))
    (v : Model e) (hv : fderiv ℂ f z v = 0) (hw : fderiv ℂ r z v ≠ 0)
    {s : Set (Model e)} (hz : s ∈ 𝓝 z) :
    ∃ a : ℂ → Model e, ContDiff ℝ ∞ a ∧ AnalyticAt ℂ a 0 ∧ a 0 = z ∧
      (∀ w, a w ∈ s) ∧ f ∘ a =ᶠ[𝓝 0] (fun _ => f z) ∧ r ∘ a =ᶠ[𝓝 0] id ∧
      ∀ᶠ y in 𝓝 z, f y = f z → a (r y) = y := by
  obtain ⟨p,hp,hu,ha⟩ := pair_inverse he hf hr hs v hv hw
  let l := fun w : ℂ => (f z,w)
  have hl : AnalyticAt ℂ l 0 := analyticAt_const.prod analyticAt_id
  have hx : l 0 = p z := by simp only [l,hp,h0]
  have hy : AnalyticAt ℂ (p.symm ∘ l) 0 := by
    refine AnalyticAt.comp ?_ hl
    rw [hx,hp]
    exact ha
  have hi : (p.symm ∘ l) 0 = z := by rw [Function.comp_apply,hx,p.left_inv hu]
  obtain ⟨a,hd,heq,hmem⟩ := extend_disk hy (hi.symm ▸ hz : s ∈ 𝓝 ((p.symm ∘ l) 0))
  have htri : ∀ᶠ w in 𝓝 (0 : ℂ), (f (a w),r (a w)) = l w := by
    have ht : l 0 ∈ p.target := hx.symm ▸ p.map_source hu
    filter_upwards [heq,hl.continuousAt (p.open_target.mem_nhds ht)] with w h₁ h₂
    rw [h₁]
    exact (congrFun hp _).symm.trans (p.right_inv h₂)
  refine ⟨a,hd,hy.congr heq.symm,heq.eq_of_nhds.trans hi,hmem,
    htri.mono (fun _ h => congrArg Prod.fst h),htri.mono (fun _ h => congrArg Prod.snd h),?_⟩
  rw [← h0] at heq
  filter_upwards [hr.continuousAt.eventually heq,p.open_source.mem_nhds hu] with y h₁ h₂
  intro h
  have hm : l (r y) = p y := by simp only [l,hp,h]
  rw [h₁,Function.comp_apply,hm,p.left_inv h₂]

end Transverse

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
