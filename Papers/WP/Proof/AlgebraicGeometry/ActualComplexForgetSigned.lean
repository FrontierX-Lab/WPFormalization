import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSignedLowering
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMixed

/-! The two recursions on signed lists using map germs on overlaps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Descent

open WP.External.TopPairing Pieces
open Collision (psi_cons psi_lower psi_lower_negative degrees)


variable {g : ℕ} (d : List ℤ) {M N : ℕ} {ι κ : Type}
    {Y : ι → Family g d.length} {Z : κ → Family g (d.length + 1)}
    [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]
    {P : Pieces Y (WP.dimension g d.length)} {Q : Pieces Z (WP.dimension g (d.length + 1))}
    {R : P.Pairs} {S : Q.Pairs}
    (F : MarkedMap S R)


open StableReal.Joint
variable (U : FiniteCover P N) (V : FiniteCover Q M)
    (a : AtlasUnion.Connections R) (b : AtlasUnion.Connections S)


variable (D : Divisors F) (hY : StableMarkedFamilyOver.chartAtlas Y)
    (hZ : StableMarkedFamilyOver.chartAtlas Z) (hr : 2 < 2 * g + d.length)

include hY hZ D hr


theorem geometric_string
    (hs : ∀ i, HasDegree F U V (exceptionConnection a b F i) 1) :
    geometricPsi g (0 :: d) =
      ∑ j ∈ Finset.range d.length, geometricPsi g (d.set j (d[j]! - 1)) := by
  rw [← Fin.sum_univ_eq_sum_range]
  by_cases hd : ∀ k ∈ d, 0 ≤ k
  · have hc := psi_cons d (g := g) hr hd 0
    rw [Nat.cast_zero] at hc
    rw [hc,string F U V a b D hY hZ hr hs]
    apply Finset.sum_congr rfl
    intro i _
    rw [show d[i.val]! = d[i] by simp [i.isLt]]
    exact (psi_lower d (g := g) hr hd i).symm
  push Not at hd
  have hn : ∃ k ∈ (0 :: d), k < 0 := by
    obtain ⟨k,hk,hl⟩ := hd
    exact ⟨k,List.mem_cons_of_mem _ hk,hl⟩
  rw [geometricPsi_vanish g _ (Or.inr (Or.inl hn))]
  symm
  apply Finset.sum_eq_zero
  intro i _
  rw [show d[i.val]! = d[i] by simp [i.isLt]]
  exact psi_lower_negative d g hd i

include a in
theorem geometric_dilaton (hd : HasDegree F U V (b 0) (2 * (g : ℝ) - 2 + d.length)) :
    geometricPsi g (1 :: d) = (2 * (g : ℝ) - 2 + d.length) * geometricPsi g d := by
  by_cases h : ∀ k ∈ d, 0 ≤ k
  · have hc := psi_cons d (g := g) hr h 1
    rw [Nat.cast_one] at hc
    rw [hc,dilaton F U V a b D hY hZ hr hd,geometricPsi_eq g d hr h]
    rfl
  push Not at h
  have hn : ∃ k ∈ (1 :: d), k < 0 := by
    obtain ⟨k,hk,hl⟩ := h
    exact ⟨k,List.mem_cons_of_mem _ hk,hl⟩
  rw [geometricPsi_vanish g _ (Or.inr (Or.inl hn)),
    geometricPsi_vanish g _ (Or.inr (Or.inl h)), mul_zero]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Descent
