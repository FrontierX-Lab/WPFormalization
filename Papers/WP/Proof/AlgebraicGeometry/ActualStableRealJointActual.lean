import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealCompact

/-! The fundamental functional and mixed Chern numbers for all stable pairs. -/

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

open MeasureTheory

def actualPair : Top hr →ₗ[ℝ] ℝ := topPair hr (actual_compact hr)

def actualIntegral : Carrier hr →ₗ[ℝ] ℝ := integrateOfCompact hr (actual_compact hr)

def actualMixed (m : ℕ) (d : Fin n → ℕ) : ℝ := compactMixed hr (actual_compact hr) m d

theorem actual_pair_independent {N : ℕ} (U : (domains hr).FiniteCover N) :
    actualPair hr = U.pair (comparisons hr) :=
  topPair_eq hr (actual_compact hr) U

theorem actual_pair_mk {N : ℕ} (U : (domains hr).FiniteCover N)
    (β : (charts hr).C.closedForms (2 * WP.dimension g n)) :
    actualPair hr (((charts hr).C.exactForms (2 * WP.dimension g n)).mkQ β) =
      ∑ k, ∫ z, (U.normalized (comparisons hr) k).realWeight z *
        β.val.val (U.piece k).target z (Pi.basisFun ℝ (Fin (2 * WP.dimension g n))) :=
  topPair_mk hr (actual_compact hr) U β

theorem actual_mixed_support (m : ℕ) (d : Fin n → ℕ)
    (hd : m + ∑ i, d i ≠ WP.dimension g n) :
    actualMixed hr m d = 0 :=
  compactMixed_support hr (actual_compact hr) m d hd

def markedProduct {A : Type} [CommRing A] (p : Fin n → A) (d : Fin n → ℕ) : A :=
  ∏ i, p i ^ d i

def mixedProduct {A : Type} [CommRing A] (k : A) (p : Fin n → A) (m : ℕ) (d : Fin n → ℕ) : A :=
  k ^ m * markedProduct p d

theorem mixedProduct_zero {A : Type} [CommRing A] (k : A) (p : Fin n → A) (d : Fin n → ℕ) :
    mixedProduct k p 0 d = markedProduct p d := by
  rw [mixedProduct, pow_zero, one_mul]

theorem actual_mixed_eq (m : ℕ) (d : Fin n → ℕ) :
    actualMixed hr m d =
      actualIntegral hr (@mixedProduct n (Carrier hr) (ring hr) (kappa₁ hr) (marked hr) m d) := rfl

theorem actual_pure (d : Fin n → ℕ) :
    actualMixed hr 0 d =
      actualIntegral hr (@markedProduct n (Carrier hr) (ring hr) (marked hr) d) := by
  rw [actual_mixed_eq, mixedProduct_zero]

theorem actual_realized (wForm : DegreeTwo hr) (hw : wForm = (2 * Real.pi ^ 2) • logarithmic hr)
    (m : ℕ) (d : Fin n → ℕ) :
    WP.External.mixedIntegral (realizedOfCompact hr (actual_compact hr) wForm hw) m d =
      actualMixed hr m d :=
  realizedOfCompact_mixed hr (actual_compact hr) wForm hw m d

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
