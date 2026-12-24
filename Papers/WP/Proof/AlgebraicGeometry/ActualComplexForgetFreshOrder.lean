import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchPresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshAnalytic

/-! The marked cotangent derivative has a single simple zero on each collision disk. -/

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


namespace Patch

open Vertical Deligne.Adjunction Metric
local notation:max "aff " R:max => Spec (CommRingCat.of R)

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}
    [Smooth C.prestable.projection] (D : Patch F C)


open scoped Classical in
theorem scalar_order (r : C.prestable.curve)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (h : ⊤ ≤ D.disk.point 0 ⁻¹ᵁ ((atlas C) r).originalOpen) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      D.scalar r =ᶠ[𝓝 0] fun z => u z * z ^
        (if ∃ t, D.disk.point 0 = C.prestable.marks t then 1 else 0 : ℕ) := by
  obtain ⟨H⟩ := D.presentation r h
  obtain ⟨ha,hb⟩ := Presentation.analytic_deriv D r H he hY hZ
  have h₀ : (0 : ℂ) ∈ closedBall (0 : ℂ) D.disk.r := mem_closedBall_self D.disk.pos.le
  let B := overPoint F D.i D.u (D.lands 0) (D.projects 0 h₀)
  have hB : B.point = D.disk.point 0 := D.position 0 h₀
  have h' : ⊤ ≤ B.point ⁻¹ᵁ ((atlas C) r).originalOpen := hB.symm ▸ h
  by_cases hm : ∃ t, D.disk.point 0 = C.prestable.marks t
  · rw [ite_eq_left hm]
    obtain ⟨t,ht⟩ := hm
    have hz : D.scalar r 0 = 0 :=
      (D.scalar_eq r 0 (D.projects 0 h₀) h').trans
        (Vertical.zero B ((Q D.i).frames 0) r h' t (hB.trans ht))
    let u := dslope (D.scalar r) 0
    have hu : AnalyticAt ℂ u 0 := by
      obtain ⟨p,hp⟩ := ha
      exact ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩
    have hn : u 0 ≠ 0 := by rw [show u 0 = _ from dslope_same _ _]; exact hb t ht
    refine ⟨u,hu,hn,Eventually.of_forall fun z => ?_⟩
    simp only [pow_one,mul_comm]
    simpa only [sub_zero,smul_eq_mul,hz] using (sub_smul_dslope (D.scalar r) 0 z).symm
  rw [ite_eq_right hm]
  refine ⟨D.scalar r,ha,?_,Eventually.of_forall fun z => by simp only [pow_zero,mul_one]⟩
  rw [D.scalar_eq r 0 (D.projects 0 h₀) h']
  exact Vertical.nonzero B ((Q D.i).frames 0) r h' (fun j hj => hm ⟨j,hB.symm.trans hj⟩)

end Patch


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
