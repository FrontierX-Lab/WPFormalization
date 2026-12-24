import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProductCoordinate

/-! Local product coordinates read from a vertical displacement. -/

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

namespace Fibre.Passage

variable {f b : Model e → Model d} {a : Model e → Model (d + 1)} {y : Model e}

theorem axis_pair (he : e = d + 1)
    (ha : AnalyticAt ℂ a y)
    (hf : Function.Surjective (fderiv ℂ f y))
    (hbf : ∀ u, fderiv ℂ b y u = 0 → fderiv ℂ f y u = 0)
    (hab : ∀ u, fderiv ℂ a y u = 0 → fderiv ℂ b y u = 0)
    (v : Model e) (hv : fderiv ℂ b y v = 0) (hw : fderiv ℂ a y v ≠ 0) :
    ∃ r : Model e → ℂ, AnalyticAt ℂ r y ∧ r y = 0 ∧
      Function.Bijective ((fderiv ℂ b y).prod (fderiv ℂ r y)) ∧
      Function.Injective (fderiv ℂ a y) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  let l : Model (d + 1) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  let r := fun z => l (a z) - l (a y)
  have hr : AnalyticAt ℂ r y := (l.analyticAt _ |>.comp ha).sub analyticAt_const
  have hd : fderiv ℂ r y = l.comp (fderiv ℂ a y) :=
    ((l.hasFDerivAt.comp y ha.differentiableAt.hasFDerivAt).sub_const _).fderiv
  have hn : fderiv ℂ r y v ≠ 0 := by rw [hd]; exact hi
  have he' : Module.finrank ℂ (Model e) = Module.finrank ℂ (Model d × ℂ) := by
    simp [Model,Module.finrank_prod,he]
  have hu := Transverse.pair_surjective _ _ hf v (hbf _ hv) hn
  have hj : Function.Injective ((fderiv ℂ f y).prod (fderiv ℂ r y)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he'
      (f := ((fderiv ℂ f y).prod (fderiv ℂ r y)).toLinearMap)).mpr hu
  have hi' : Function.Injective ((fderiv ℂ b y).prod (fderiv ℂ r y)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u h
    apply (injective_iff_map_eq_zero _).mp hj
    exact Prod.ext (hbf u (congrArg Prod.fst h))
      (show fderiv ℂ r y u = 0 from congrArg Prod.snd h)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he'
    (f := ((fderiv ℂ b y).prod (fderiv ℂ r y)).toLinearMap)).mp hi'
  refine ⟨r,hr,sub_self _,⟨hi',hs⟩,(injective_iff_map_eq_zero _).mpr ?_⟩
  intro u h
  apply (injective_iff_map_eq_zero _).mp hi'
  refine Prod.ext (hab _ h) ?_
  change fderiv ℂ r y u = 0
  rw [hd, ContinuousLinearMap.comp_apply, h, map_zero]

end Fibre.Passage
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
