import Papers.WP.Proof.External.Classical.ActualMeasuredChernAtlas

/-! Local real primitives with the same jumps determine the same de Rham class. -/

noncomputable section
set_option autoImplicit false
open ContinuousAlternatingMap Filter
open scoped ContDiff Topology

namespace WP.Geometry.Cohomology

variable {ι A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : OpenSmoothChartArrows ι A E}

open OpenSmoothChartArrows

/-- The potential is local. Its jump is prescribed separately on each chart arrow. -/
structure LocalGaugePotential (C : OpenSmoothChartArrows ι A E)
    (α : C.forms 2) (jump : A → E → ModelForm E 1) where
  localForm : ι → E → ModelForm E 1
  smooth : ∀ i, ContDiffOn ℝ ∞ (localForm i) (C.chart i)
  derivative : ∀ i x, x ∈ C.chart i → extDeriv (localForm i) x = α.val i x
  changeLocal : ∀ a x, x ∈ C.overlap a → localForm (C.source a) x =
    (localForm (C.target a) (C.arrow a x)).compContinuousLinearMap (fderiv ℝ (C.arrow a) x) +
      jump a x

namespace LocalGaugePotential

variable {α β : C.forms 2} {j k : A → E → ModelForm E 1}

def add (u : LocalGaugePotential C α j) (v : LocalGaugePotential C β k) :
    LocalGaugePotential C (α + β) (j + k) where
  localForm i := u.localForm i + v.localForm i
  smooth i := (u.smooth i).add (v.smooth i)
  derivative i x hx := extDeriv_add
    (((u.smooth i).contDiffAt ((C.chartOpen i).mem_nhds hx)).differentiableAt (by simp))
    (((v.smooth i).contDiffAt ((C.chartOpen i).mem_nhds hx)).differentiableAt (by simp)) |>.trans
      (congrArg₂ (· + ·) (u.derivative i x hx) (v.derivative i x hx))
  changeLocal a x hx := by
    simp only [Pi.add_apply, u.changeLocal a x hx, v.changeLocal a x hx]
    rw [add_add_add_comm]
    exact congrArg (· + (j a x + k a x))
      (map_add (compContinuousLinearMapCLM (fderiv ℝ (C.arrow a) x)) _ _).symm

def scale (u : LocalGaugePotential C α j) (r : ℝ) :
    LocalGaugePotential C (r • α) (r • j) where
  localForm i := r • u.localForm i
  smooth i := (u.smooth i).const_smul r
  derivative i x hx := by
    rw [extDeriv_smul, u.derivative i x hx]
    rfl
  changeLocal a x hx := by
    simp only [Pi.smul_apply, u.changeLocal a x hx, smul_add]
    exact congrArg (· + r • j a x)
      (map_smul (compContinuousLinearMapCLM (fderiv ℝ (C.arrow a) x)) r _).symm

/-- Local primitives glue when their prescribed jumps vanish. -/
theorem global_of_zero (u : LocalGaugePotential C α 0) :
    ∃ ξ : C.forms 1, C.differential 1 ξ = α := by
  let ξ : C.forms 1 := ⟨fun i => (C.chart i).indicator (u.localForm i), by
    refine ⟨fun i => (u.smooth i).congr fun _ hx => Set.indicator_of_mem hx _,
      fun _ _ hx => Set.indicator_of_notMem hx _, ?_⟩
    intro a x hx
    dsimp only
    rw [Set.indicator_of_mem (C.overlapSub a hx), Set.indicator_of_mem (C.mapsTo a hx)]
    simpa only [Pi.zero_apply, add_zero] using u.changeLocal a x hx⟩
  refine ⟨ξ, Subtype.ext ?_⟩
  funext i x
  by_cases hx : x ∈ C.chart i
  · rw [C.differential_apply ξ i hx]
    have he : ξ.val i =ᶠ[𝓝 x] u.localForm i := by
      filter_upwards [(C.chartOpen i).mem_nhds hx] with y hy
      exact Set.indicator_of_mem hy _
    exact he.extDeriv_eq.trans (u.derivative i x hx)
  · rw [(C.differential 1 ξ).property.2.1 i x hx, α.property.2.1 i x hx]

theorem difference_exact (u : LocalGaugePotential C α j) (v : LocalGaugePotential C β j) :
    ∃ ξ : C.forms 1, C.differential 1 ξ = α - β := by
  have p := u.add (v.scale (-1))
  simp only [neg_one_smul, add_neg_cancel, ← sub_eq_add_neg] at p
  exact p.global_of_zero

end LocalGaugePotential

end WP.Geometry.Cohomology
