import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskParametrization

/-! Every regular fibre coordinate is transverse to the marked collision section. -/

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

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}

namespace System

variable (S : System F C) (i j : Fin S.size)

theorem density_regular [Smooth C.prestable.projection]
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z) (t : Fin n)
    (h : Projection.collides (stableSystem hr) Q (S.patch i).i t ((S.patch i).a 0)) :
    deriv (F.density (S.patch i).i t ∘ (S.patch i).a) 0 ≠ 0 := by
  let A := S.patch i
  have h₀ := mem_closedBall_self (x := (0 : ℂ)) A.disk.pos.le
  let u := eqToHom (congrArg (P.curve (F.onIndex A.i)) (A.projects 0 h₀)) ≫ A.u
  have hs : Smooth (P.curve (F.onIndex A.i) (F.onChart A.i (A.a 0))).prestable.projection := by
    rw [← u.hom_over]
    infer_instance
  have hx := A.lands 0
  have hq := F.rank_smooth hr hY hZ _ hx hs
  obtain ⟨v,hv,hv'⟩ := F.vertical hr hY hZ _ hx t u ((F.zero_iff hr _ _ hx).mpr h)
  have h₁ : F.onChart A.i ∘ A.a =ᶠ[𝓝 0] (fun _ => A.x) := by
    filter_upwards [closedBall_mem_nhds (0 : ℂ) A.disk.pos] with y hy
    exact A.projects y hy
  have ha := (A.analytic 0 h₀).differentiableAt.hasDerivAt
  have hb := (F.analytic A.i _ hx).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 ha
  let L := (fderiv ℂ (F.onChart A.i) (A.a 0)).toLinearMap
  have hk : L (deriv A.a 0) = 0 := by
    exact hb.deriv.symm.trans (h₁.deriv_eq.trans (deriv_const _ _))
  have hd : Module.finrank ℂ (LinearMap.ker L) = 1 := by
    have h₂ := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hq,finrank_top] at h₂
    simp only [Model,Module.finrank_pi,Fintype.card_fin] at h₂
    exact Nat.add_left_cancel (h₂.trans he)
  let w : LinearMap.ker L := ⟨deriv A.a 0,hk⟩
  have hw : w ≠ 0 := fun h₀ => A.regular (mem_ball_self A.disk.pos) (congrArg Subtype.val h₀)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' w hw).mp hd ⟨v,hv⟩
  have hc' : c • deriv A.a 0 = v := congrArg Subtype.val hc
  have h₃ := (F.analytic_density A.i t _ hx).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 ha
  intro h₄
  apply hv'
  rw [← hc',map_smul,← h₃.deriv,show deriv (F.density A.i t ∘ A.a) 0 = 0 from h₄,smul_zero]

end System


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
