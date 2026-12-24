import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionChart

/-! The old position of the extra mark is a local coordinate on a regular complex disk. -/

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

def axis : Model 1 ≃L[ℂ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => z 0
    invFun := fun w _ => w
    left_inv := by intro z; funext i; rw [Subsingleton.elim i 0]
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem read_axis (f : Model 1 → Model 1) (hf : AnalyticAt ℂ f 0)
    (hn : fderiv ℂ f 0 ≠ 0) :
    AnalyticAt ℂ (axis ∘ f ∘ axis.symm) 0 ∧ deriv (axis ∘ f ∘ axis.symm) 0 ≠ 0 := by
  have ha : AnalyticAt ℂ f (axis.symm 0) := by rw [map_zero]; exact hf
  have h := axis.hasFDerivAt.comp (0 : ℂ)
    (ha.differentiableAt.hasFDerivAt.comp 0 axis.symm.hasFDerivAt)
  refine ⟨(axis.analyticAt _).comp (ha.comp (axis.symm.analyticAt _)),?_⟩
  intro h₀
  apply hn
  ext z i
  have he := fderiv_eq_smul_deriv (f := axis ∘ f ∘ axis.symm) (x := 0) (axis z)
  rw [h₀,smul_zero,h.fderiv] at he
  change axis (fderiv ℂ f (axis.symm 0) (axis.symm (axis z))) = 0 at he
  rw [map_zero,ContinuousLinearEquiv.symm_apply_apply] at he
  rw [Subsingleton.elim i 0]
  exact he

end Fibre.Position

namespace Projection

open Fibre.Position

variable (hr : 2 < 2 * g + n) {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P)

theorem position_disk (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    {C : StableMarkedCurveFamily k g n} [Smooth C.prestable.projection]
    (u : P.curve (F.onIndex i) (F.onChart i z) ⟶ C)
    (f : ℂ → Model e) (hf : AnalyticAt ℂ f 0) (hf₀ : f 0 = z)
    (hn : deriv f 0 ≠ 0) (hc : F.onChart i ∘ f =ᶠ[𝓝 0] fun _ => F.onChart i z)
    {U : Scheme.{0}} [IsAffine U] (l : U ⟶ C.prestable.curve) [IsOpenImmersion l]
    (A : LocalChart (l ≫ C.prestable.projection) 1) {w : Model 1} (hw : w ∈ A.domain)
    (hy : A.point w ≫ l = (F.fixed i hz u).point) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = w 0 ∧ deriv g 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 0, (fun _ => g t) ∈ A.domain ∧ ∃ (ht : f t ∈ (Q i).coordinates.domain)
        (h : F.onChart i (f t) = F.onChart i z),
          F.atPoint i ht h u = A.point (fun _ => g t) ≫ l := by
  have ha : AnalyticAt ℂ f (axis 0) := by rw [map_zero]; exact hf
  have hn' : fderiv ℂ (f ∘ axis) 0 ≠ 0 := by
    rw [(ha.differentiableAt.hasFDerivAt.comp 0 axis.hasFDerivAt).fderiv,map_zero]
    intro h
    exact hn (DFunLike.congr_fun h (fun _ => 1))
  obtain ⟨p,hp,hp₀,hp',hv⟩ := F.position_in_chart hr he hY hZ i hz u (f ∘ axis)
    (ha.comp (axis.analyticAt _)) hf₀ hn'
    (axis.continuousAt.eventually (show ∀ᶠ t in 𝓝 (axis 0),
      F.onChart i (f t) = F.onChart i z by rw [map_zero]; exact hc)) l A hw hy
  obtain ⟨hd,hd'⟩ := read_axis p hp hp'
  refine ⟨_,hd,?_,hd',?_⟩
  · rw [Function.comp_apply,Function.comp_apply,map_zero,hp₀]
    rfl
  rw [← axis.symm.map_zero] at hv
  filter_upwards [axis.symm.continuousAt.eventually hv] with t ht
  change axis.symm (axis (p (axis.symm t))) ∈ A.domain ∧
    ∃ (h : f t ∈ (Q i).coordinates.domain) (e : F.onChart i (f t) = F.onChart i z),
      F.atPoint i h e u = A.point (axis.symm (axis (p (axis.symm t)))) ≫ l
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact ht

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
