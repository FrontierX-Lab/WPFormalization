import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealTrinion

/-! Uniqueness of the degree two classes and the full bracket at the rational trinion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open ComplexEtale WP.Geometry.Cohomology
variable (hr : 2 < 2 * g + n)

local notation "r₀" => (show 2 < 2 * 0 + 3 from by decide)

theorem trinion_vanish : Subsingleton (DegreeTwo r₀) := by
  let e := (charts r₀).C.evenClassCohomologyEquiv 1
  have h := ModuleCat.subsingleton_of_isZero (above_dimension r₀ 2 (by decide))
  exact ⟨fun a b => e.injective (h.elim _ _)⟩

theorem trinion_wolpert (κ ω : DegreeTwo r₀) :
    ω = (2 * Real.pi ^ 2) • κ := trinion_vanish.elim _ _

def threePoint : WP.External.DMClasses.{0} 0 3 :=
  realized r₀ trinion_valuative 0 0 (trinion_wolpert _ _)

theorem trinion_unique (κ ω : DegreeTwo r₀) (hw : ω = (2 * Real.pi ^ 2) • κ) :
    realized r₀ trinion_valuative κ ω hw = threePoint := by
  obtain rfl := trinion_vanish.elim 0 κ
  obtain rfl := trinion_vanish.elim 0 ω
  rfl

theorem threePoint_mixed (m : ℕ) (d : Fin 3 → ℕ) :
    WP.External.mixedIntegral threePoint m d = if m + ∑ i, d i = 0 then 1 else 0 :=
  trinion_mixed 0 0 (trinion_wolpert _ _) m d

theorem threePoint_bracket (d : Fin 3 → ℕ) :
    WP.External.geometricBracket threePoint d = if d = 0 then 1 else 0 := by
  by_cases h : d = 0
  · subst d
    simp [WP.External.geometricBracket, WP.dimension, WP.Stable, threePoint_mixed,
      WP.oddFactorial]
  · have hs : ¬ ∑ i, d i ≤ WP.dimension 0 3 := by
      intro he
      apply h
      have ht : ∑ i, d i = 0 := Nat.eq_zero_of_le_zero he
      exact funext fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp ht i (Finset.mem_univ i)
    simp [WP.External.geometricBracket, h, hs]


end WP.AlgebraicGeometry.MarkedCurves.StableReal
