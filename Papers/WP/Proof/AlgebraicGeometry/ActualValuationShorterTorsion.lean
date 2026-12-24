import Papers.WP.Proof.AlgebraicGeometry.ActualValuationSmallestRelation

/-! A relation that can always be shortened forces freeness over a valuation ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection

open IsLocalRing


def Shortens (V M : Type) [CommRing V] [IsDomain V] [ValuationRing V]
    [AddCommGroup M] [Module V M] : Prop :=
  ∀ (a : V), a ≠ 0 → a ∈ maximalIdeal V → ∀ x : M, a • x = 0 →
    ∃ (b : V) (t : V) (y : M), ¬ a ∣ b ∧ t ∈ maximalIdeal V ∧ b • (x + t • y) = 0

variable {V M : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [AddCommGroup M] [Module V M]

theorem free_of_shortens [Module.FinitePresentation V M] (h : Shortens V M) :
    Module.Free V M := by
  obtain ⟨n,f,hf,hm⟩ := minimal (V := V) (M := M)
  by_cases hn : f.ker = ⊥
  · exact Module.Free.of_equiv (LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hn,hf⟩)
  obtain ⟨x,i,hx,hne,hd⟩ := smallest f.ker (Module.FinitePresentation.fg_ker f hf) hn
  let a := x i
  choose v hv using hd x hx
  have e : x = a • v := funext hv
  have vi : v i = 1 := mul_left_cancel₀ hne ((hv i).symm.trans (mul_one _).symm)
  have ha : a • f v = 0 := by rw [← map_smul,← e]; exact hx
  obtain ⟨b,t,y,hb,ht,hy⟩ := h a hne (hm x hx i) (f v) ha
  obtain ⟨w,rfl⟩ := hf y
  have hw : b • (v + t • w) ∈ f.ker := by rw [LinearMap.mem_ker,map_smul,map_add,map_smul,hy]
  have he : a ∣ b * (v i + t * w i) := hd _ hw i
  have hu : IsUnit (v i + t * w i) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [vi]
    intro h
    have H := (maximalIdeal V).sub_mem h ((maximalIdeal V).mul_mem_right (w i) ht)
    rw [add_sub_cancel_right] at H
    exact notMem_maximalIdeal.mpr isUnit_one H
  exact (hb (hu.dvd_mul_right.mp he)).elim
end WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection
