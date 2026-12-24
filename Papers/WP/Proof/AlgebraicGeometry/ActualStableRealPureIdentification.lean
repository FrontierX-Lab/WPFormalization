import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealGeometricPsi

/-! Pure identification, with arbitrary dimension and no assumption about numerical recursions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

private theorem ofFn_aux (l : List ℤ) (d : Fin n → ℕ)
    (he : l = List.ofFn (Int.ofNat ∘ d)) (hn : n = l.length) :
    geometricPsi g l = actualMixed hr 0 d := by
  subst n
  have e : l.get = Int.ofNat ∘ d := List.ofFn_injective ((List.ofFn_get l).trans he)
  have hp : ∀ a ∈ l, 0 ≤ a := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    rw [e]
    exact Int.natCast_nonneg _
  rw [geometricPsi_eq g l hr hp, e]
  rfl

theorem geometricPsi_ofFn (d : Fin n → ℕ) :
    geometricPsi g ((List.ofFn d).map Int.ofNat) = actualMixed hr 0 d := by
  rw [List.map_ofFn]
  exact ofFn_aux hr _ d rfl List.length_ofFn.symm

theorem geometricPsi_integral (d : Fin n → ℕ) :
    actualIntegral hr (@markedProduct n (Carrier hr) (ring hr) (marked hr) d) =
      geometricPsi g ((List.ofFn d).map Int.ofNat) :=
  (actual_pure hr d).symm.trans (geometricPsi_ofFn hr d).symm

theorem pure_identification (P : WP.PsiTheory) (hp : P.psi = geometricPsi)
    (w : DegreeTwo hr) (hw : w = (2 * Real.pi ^ 2) • logarithmic hr) (d : Fin n → ℕ) :
    let D := realizedOfCompact hr (actual_compact hr) w hw
    D.integral (∏ i, D.psi i ^ d i) = WP.pure P g (List.ofFn d) := by
  rw [WP.pure, hp]
  exact geometricPsi_integral hr d

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
