import Papers.WP.Proof.AlgebraicGeometry.ActualRationalTwoComponentCover

/-! Smoothness and finite type of the two-component scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.RationalGluing

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {n : ℕ} {A B C : Model n} {T S : Scheme.{0}}

open SelectedChart

theorem geometry (hn : 4 ≤ n) (h : RepresentsTwo A) :
    QuasiCompact A.ground ∧ SmoothOfRelativeDimension (n - 3) A.ground := by
  obtain ⟨V, hf, hv⟩ := selected_cover hn h
  constructor
  · apply (quasiCompact_iff_compactSpace A.ground).mpr
    constructor
    rw [← Scheme.Cover.iUnion_range V]
    apply isCompact_iUnion
    intro i
    have := (hv i).1
    exact isCompact_range (V.f i).continuous
  exact (IsZariskiLocalAtSource.iff_of_openCover
    (P := @SmoothOfRelativeDimension (n - 3)) V).mpr (fun i => (hv i).2)

/-- A smooth separated scheme of finite type over the complex point, of dimension
n - 3, with the universal rational marked family on the complete two-component open. -/
theorem smooth_two_component_scheme (hn : 4 ≤ n) :
    ∃ A : Model n, QuasiCompact A.ground ∧ LocallyOfFinitePresentation A.ground ∧
      IsSeparated A.ground ∧ SmoothOfRelativeDimension (n - 3) A.ground ∧
      TwoComponents A.family ∧ RepresentsTwo A := by
  obtain ⟨A, hp, hs, hf, hr⟩ := two_component_scheme hn
  obtain ⟨hc, hd⟩ := geometry hn hr
  exact ⟨A, hc, hp, hs, hd, hf, hr⟩

end WP.AlgebraicGeometry.MarkedCurves.RationalGluing
