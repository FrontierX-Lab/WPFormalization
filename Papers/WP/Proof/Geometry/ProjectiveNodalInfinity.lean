import Papers.WP.Proof.Geometry.ProjectiveNodalProper
import Mathlib.Geometry.Manifold.ContMDiff.Basic

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open OnePoint Set Topology
open OnePointMobiusTopology

theorem reciprocal_eq_infty_iff (x : PLine) :
    reciprocal x = (∞ : PLine) ↔ x = ((0 : ℂ) : PLine) := by
  constructor
  · intro h
    have he := congrArg reciprocal h
    simpa only [reciprocal_involutive x, reciprocal_infty] using he
  · rintro rfl
    exact reciprocal_zero

theorem reciprocal_coe_ne_zero (u : ℂ) :
    reciprocal (u : PLine) ≠ ((0 : ℂ) : PLine) := by
  intro h
  have he := congrArg reciprocal h
  exact OnePoint.coe_ne_infty u (by
    simpa only [reciprocal_involutive (u : PLine), reciprocal_zero] using he)

/-- The infinity chart: x=1/u, y=t*u, including u=0 as x=infinity. -/
def leftInfinity (z : ℂ × ℂ) : Total :=
  ⟨(z.1, (reciprocal (z.2 : PLine), ((z.1 * z.2 : ℂ) : PLine))),
    (equation_reciprocal_left _ _ _).mpr rfl⟩

theorem continuous_leftInfinity : Continuous leftInfinity :=
  (continuous_fst.prodMk
    ((continuous_reciprocal.comp (OnePoint.continuous_coe.comp continuous_snd)).prodMk
      (OnePoint.continuous_coe.comp (continuous_fst.mul continuous_snd)))).subtype_mk _

theorem leftInfinity_isEmbedding : IsEmbedding leftInfinity := by
  let f : Total → ℂ × PLine := fun p => (p.val.1, reciprocal p.val.2.1)
  have hf : Continuous f :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_reciprocal.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
  apply IsEmbedding.of_comp continuous_leftInfinity hf
  have he : f ∘ leftInfinity = fun z : ℂ × ℂ => (z.1, (z.2 : PLine)) := by
    funext z
    exact Prod.ext rfl (reciprocal_involutive (z.2 : PLine))
  rw [he]
  exact IsEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe.isEmbedding

theorem leftInfinity_range : range leftInfinity =
    {p : Total | p.val.2.1 ≠ ((0 : ℂ) : PLine)} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact reciprocal_coe_ne_zero z.2
  · intro hx
    change p.val.2.1 ≠ ((0 : ℂ) : PLine) at hx
    have hr : reciprocal p.val.2.1 ≠ (∞ : PLine) := by
      exact fun h => hx ((reciprocal_eq_infty_iff _).mp h)
    obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.mp hr
    have hxu : reciprocal (u : PLine) = p.val.2.1 := by
      rw [hu, reciprocal_involutive]
    have hy : p.val.2.2 ≠ (∞ : PLine) := by
      intro hy
      have hp := p.property
      rw [hy, equation_infty_right] at hp
      exact hx hp
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.mp hy
    have he : y = p.val.1 * u := by
      apply (equation_reciprocal_left _ _ _).mp
      rw [hxu, hy]
      exact p.property
    refine ⟨(p.val.1, u), Subtype.ext (Prod.ext rfl (Prod.ext hxu ?_))⟩
    change ((p.val.1 * u : ℂ) : PLine) = p.val.2.2
    rw [← he, hy]

theorem leftInfinity_isOpenEmbedding : IsOpenEmbedding leftInfinity := by
  refine ⟨leftInfinity_isEmbedding, ?_⟩
  rw [leftInfinity_range]
  exact isOpen_ne.preimage (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))

def swapTotal : Total ≃ₜ Total where
  toFun p := ⟨(p.val.1, (p.val.2.2, p.val.2.1)), (equation_symm _ _ _).mp p.property⟩
  invFun p := ⟨(p.val.1, (p.val.2.2, p.val.2.1)), (equation_symm _ _ _).mp p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.prodMk
    ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd))).comp
      continuous_subtype_val |>.subtype_mk _
  continuous_invFun := (continuous_fst.prodMk
    ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd))).comp
      continuous_subtype_val |>.subtype_mk _

def rightInfinity (z : ℂ × ℂ) : Total := swapTotal (leftInfinity z)

theorem rightInfinity_isOpenEmbedding : IsOpenEmbedding rightInfinity :=
  swapTotal.isOpenEmbedding.comp leftInfinity_isOpenEmbedding

theorem rightInfinity_range : range rightInfinity =
    {p : Total | p.val.2.2 ≠ ((0 : ℂ) : PLine)} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact reciprocal_coe_ne_zero z.2
  · intro hy
    have hm : swapTotal.symm p ∈ range leftInfinity := by
      rw [leftInfinity_range]
      exact hy
    obtain ⟨z, hz⟩ := hm
    exact ⟨z, by change swapTotal (leftInfinity z) = p; rw [hz, swapTotal.apply_symm_apply]⟩

@[simp] theorem parameter_leftInfinity (z : ℂ × ℂ) : parameter (leftInfinity z) = z.1 := rfl
@[simp] theorem parameter_rightInfinity (z : ℂ × ℂ) : parameter (rightInfinity z) = z.1 := rfl

/-- These three actual open coordinate maps cover the unchanged total space. -/
theorem total_chart_cover (p : Total) :
    p ∈ range affineTotal ∨ p ∈ range leftInfinity ∨ p ∈ range rightInfinity := by
  by_cases hx : p.val.2.1 = (∞ : PLine)
  · right; left
    rw [leftInfinity_range]
    change p.val.2.1 ≠ ((0 : ℂ) : PLine)
    rw [hx]
    exact OnePoint.infty_ne_coe _
  · by_cases hy : p.val.2.2 = (∞ : PLine)
    · right; right
      rw [rightInfinity_range]
      change p.val.2.2 ≠ ((0 : ℂ) : PLine)
      rw [hy]
      exact OnePoint.infty_ne_coe _
    · left
      rw [affineTotal_range]
      exact ⟨hx, hy⟩

end WP.Geometry.ProjectiveNodal
