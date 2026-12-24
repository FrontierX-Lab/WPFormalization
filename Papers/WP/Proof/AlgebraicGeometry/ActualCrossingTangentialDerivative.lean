import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeComplement

/-! At a normal crossing, differentiation in a different coordinate preserves double zeros. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Crossing

open Filter Metric
open scoped _root_.Topology ContDiff

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


def axis (j : Fin d) : ℂ →L[ℝ] Model d := ContinuousLinearMap.single ℝ (fun _ => ℂ) j

def part (j : Fin d) (f : Model d → E) (x : Model d) : ℂ →L[ℝ] E := (fderiv ℝ f x).comp (axis j)

theorem axis_eq (j : Fin d) (z : ℂ) : axis j z j = z :=
  Pi.single_eq_same _ _

theorem axis_ne {i j : Fin d} (h : i ≠ j) (z : ℂ) : axis j z i = 0 :=
  Pi.single_eq_of_ne h _

def DoubleZero (s : Finset (Fin d)) (f : Model d → E) : Prop :=
  ∀ᶠ x in 𝓝 (0 : Model d), ∀ i ∈ s, x i = 0 → f x = 0 ∧ fderiv ℝ f x = 0

def LocallySmooth (f : Model d → E) : Prop := ∀ᶠ x in 𝓝 (0 : Model d), ContDiffAt ℝ ∞ f x

variable {f : Model d → E}

theorem LocallySmooth.along (h : LocallySmooth f) (j : Fin d) : LocallySmooth (part j f) := by
  filter_upwards [h] with x hx
  exact ((ContinuousLinearMap.compL ℝ ℂ (Model d) E).flip (axis j)).contDiff.contDiffAt.comp x
    (hx.fderiv_right (m := ∞) (by simp))

theorem part_symm {x : Model d} (h : ContDiffAt ℝ ∞ f x) (j : Fin d) (v : Model d) (w : ℂ) :
    fderiv ℝ (part j f) x v w = fderiv ℝ (fderiv ℝ f) x (axis j w) v := by
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he : part j f = ((ContinuousLinearMap.compL ℝ ℂ (Model d) E).flip (axis j))
      ∘ fderiv ℝ f := rfl
  rw [he,fderiv_comp _ ((ContinuousLinearMap.compL ℝ ℂ (Model d) E).flip (axis j)).differentiableAt
    hd,ContinuousLinearMap.fderiv]
  exact h.isSymmSndFDerivAt (by simp) v (axis j w)

theorem DoubleZero.along {s : Finset (Fin d)} (h : DoubleZero s f) (hr : LocallySmooth f)
    {j : Fin d} (hj : j ∉ s) : DoubleZero s (part j f) := by
  unfold DoubleZero at *
  filter_upwards [hr,eventually_eventually_nhds.mpr h] with x hx hv
  intro i hi hxi
  refine ⟨?_,ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_⟩
  · unfold part
    rw [(hv.self_of_nhds i hi hxi).2]
    rfl
  rw [part_symm hx]
  let g : ℂ → Model d := fun z => x + axis j z
  have hg : HasFDerivAt g (axis j) 0 := (axis j).hasFDerivAt.const_add x
  have hg₀ : g 0 = x := by simp [g]
  have he : fderiv ℝ f ∘ g =ᶠ[𝓝 0] fun _ => 0 := by
    have ht := hg.continuousAt.tendsto
    rw [hg₀] at ht
    filter_upwards [ht.eventually hv] with z hz
    exact (hz i hi (by simp [g,axis_ne (show i ≠ j from fun e => hj (e ▸ hi)),hxi])).2
  have he' := he.fderiv_eq (𝕜 := ℝ)
  have hd := (hx.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [fderiv_comp _ (by rwa [hg₀]) hg.differentiableAt,hg₀,hg.fderiv,
    fderiv_fun_const] at he'
  exact DFunLike.congr_fun (DFunLike.congr_fun he' w) v

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Crossing
