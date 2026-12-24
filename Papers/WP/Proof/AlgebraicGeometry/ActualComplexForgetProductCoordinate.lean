import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetVerticalTangent

/-! Local product coordinates using the collision section as vertical coordinate. -/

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

theorem pair_surjective (a : Model e →L[ℂ] Model d) (b : Model e →L[ℂ] ℂ)
    (ha : Function.Surjective a) (v : Model e) (hv : a v = 0) (hw : b v ≠ 0) :
    Function.Surjective (a.prod b) := by
  rintro ⟨x,w⟩
  obtain ⟨u,hu⟩ := ha x
  refine ⟨u + ((w - b u) / b v) • v, ?_⟩
  simp [hu,hv,map_smul,div_mul_cancel₀ _ hw]

theorem pair_inverse (he : e = d + 1)
    (hf : AnalyticAt ℂ f z) (hr : AnalyticAt ℂ r z)
    (hs : Function.Surjective (fderiv ℂ f z))
    (v : Model e) (hv : fderiv ℂ f z v = 0) (hw : fderiv ℂ r z v ≠ 0) :
    ∃ p : OpenPartialHomeomorph (Model e) (Model d × ℂ),
      (⇑p = fun y => (f y,r y)) ∧ z ∈ p.source ∧ AnalyticAt ℂ p.symm (f z,r z) := by
  let g := fun y => (f y,r y)
  have hg : AnalyticAt ℂ g z := hf.prod hr
  let L := fderiv ℂ g z
  have hl : L = (fderiv ℂ f z).prod (fderiv ℂ r z) :=
    (hf.differentiableAt.hasFDerivAt.prodMk hr.differentiableAt.hasFDerivAt).fderiv
  have hu : Function.Surjective L := by
    rw [hl]
    exact pair_surjective _ _ hs v hv hw
  have hdim : Module.finrank ℂ (Model e) = Module.finrank ℂ (Model d × ℂ) := by
    simp [Model,Module.finrank_prod,he]
  have hi : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := L.toLinearMap)).mpr hu
  let l := (LinearEquiv.ofBijective L.toLinearMap ⟨hi,hu⟩).toContinuousLinearEquiv
  have ht : HasStrictFDerivAt g (l : Model e →L[ℂ] Model d × ℂ) z := hg.hasStrictFDerivAt
  let p := ht.toOpenPartialHomeomorph g
  have h0 : z ∈ p.source := ht.mem_toOpenPartialHomeomorph_source
  exact ⟨p,rfl,h0,p.analyticAt_symm' (i := l) h0 hg rfl⟩

end Transverse

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
