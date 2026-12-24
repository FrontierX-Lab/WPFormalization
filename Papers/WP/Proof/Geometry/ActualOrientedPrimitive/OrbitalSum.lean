import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.Fibers
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! Reindexing all genuine oriented classes and ALL positive repetitions.
Absolute convergence is explicit; no finite-length truncation replaces a sum. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups BigOperators
namespace WP.Geometry.ActualOrientedPrimitive
open HyperbolicModel HyperbolicModel.PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [hfree : IsCancelSMul Γ ℍ]

/-- The proven two sheets, retaining the original n+1 repetition index. -/
def repetitionEquiv : (Classes.Primitive Γ × ℕ) × Bool ≃ Primitive Γ × ℕ where
  toFun p := (twoSheetEquiv Γ (p.1.1, p.2), p.1.2)
  invFun p := ((((twoSheetEquiv Γ).symm p.1).1, p.2), ((twoSheetEquiv Γ).symm p.1).2)
  left_inv := by
    rintro ⟨⟨u, n⟩, b⟩
    change ((((twoSheetEquiv Γ).symm (twoSheetEquiv Γ (u, b))).1, n),
      ((twoSheetEquiv Γ).symm (twoSheetEquiv Γ (u, b))).2) = ((u, n), b)
    rw [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨u, n⟩
    change (twoSheetEquiv Γ ((twoSheetEquiv Γ).symm u), n) = (u, n)
    rw [Equiv.apply_symm_apply]

@[simp] theorem forget_repetitionEquiv (p : (Classes.Primitive Γ × ℕ) × Bool) :
    (forget Γ (repetitionEquiv Γ p).1, (repetitionEquiv Γ p).2) = p.1 := by
  rcases p with ⟨⟨u, n⟩, b⟩
  change (forget Γ (twoSheetEquiv Γ (u, b)), n) = (u, n)
  rw [forget_twoSheetEquiv]

/-- Absolute summability of half the pullback along the genuine two-point
cover, with no omitted repetition or exceptional fiber. -/
theorem summable_half_forget (f : Classes.Primitive Γ × ℕ → ℂ)
    (hf : Summable (fun p => ‖f p‖)) :
    Summable (fun p : Primitive Γ × ℕ => ‖f (forget Γ p.1, p.2) / 2‖) := by
  have hprod : Summable (fun p : (Classes.Primitive Γ × ℕ) × Bool => ‖f p.1‖ / 2) := by
    apply (summable_prod_of_nonneg (fun _ => by positivity)).mpr
    refine ⟨fun p => (hasSum_fintype (fun _ : Bool => ‖f p‖ / 2)).summable, ?_⟩
    have heq : (fun p => ∑' _ : Bool, ‖f p‖ / 2) = (fun p => ‖f p‖) := by
      funext p
      rw [tsum_fintype]
      simp only [Fintype.sum_bool]
      ring
    rw [heq]
    exact hf
  rw [← (repetitionEquiv Γ).summable_iff]
  simpa [Function.comp_def, forget_repetitionEquiv, norm_div] using hprod

/-- The full two-orientation sum of half a geometric summand is exactly the
old unoriented sum. This is equality of absolutely convergent complex sums. -/
theorem tsum_half_forget_eq (f : Classes.Primitive Γ × ℕ → ℂ)
    (hf : Summable (fun p => ‖f p‖)) :
    (∑' p : Primitive Γ × ℕ, f (forget Γ p.1, p.2) / 2) = ∑' p, f p := by
  have hs := (summable_half_forget Γ f hf).of_norm
  have he : Summable (fun p : (Classes.Primitive Γ × ℕ) × Bool => f p.1 / 2) := by
    rw [← (repetitionEquiv Γ).summable_iff] at hs
    simpa only [Function.comp_def, forget_repetitionEquiv] using hs
  calc
    _ = ∑' p : (Classes.Primitive Γ × ℕ) × Bool, f p.1 / 2 := by
      simpa only [forget_repetitionEquiv] using
        ((repetitionEquiv Γ).tsum_eq (fun p => f (forget Γ p.1, p.2) / 2)).symm
    _ = ∑' p : Classes.Primitive Γ × ℕ, ∑' _ : Bool, f p / 2 := he.tsum_prod
    _ = _ := by
      apply tsum_congr
      intro p
      rw [tsum_fintype]
      simp only [Fintype.sum_bool]
      ring

/-- Absolute sums themselves have exactly the same normalization. -/
theorem tsum_norm_half_forget_eq (f : Classes.Primitive Γ × ℕ → ℂ)
    (hf : Summable (fun p => ‖f p‖)) :
    (∑' p : Primitive Γ × ℕ, ‖f (forget Γ p.1, p.2) / 2‖) = ∑' p, ‖f p‖ := by
  have hs := summable_half_forget Γ f hf
  have he : Summable (fun p : (Classes.Primitive Γ × ℕ) × Bool => ‖f p.1‖ / 2) := by
    rw [← (repetitionEquiv Γ).summable_iff] at hs
    simpa [Function.comp_def, forget_repetitionEquiv, norm_div] using hs
  calc
    _ = ∑' p : (Classes.Primitive Γ × ℕ) × Bool, ‖f p.1‖ / 2 := by
      simpa [Function.comp_def, forget_repetitionEquiv, norm_div] using
        ((repetitionEquiv Γ).tsum_eq (fun p => ‖f (forget Γ p.1, p.2) / 2‖)).symm
    _ = ∑' p : Classes.Primitive Γ × ℕ, ∑' _ : Bool, ‖f p‖ / 2 := he.tsum_prod
    _ = _ := by
      apply tsum_congr
      intro p
      rw [tsum_fintype]
      simp only [Fintype.sum_bool]
      ring

end WP.Geometry.ActualOrientedPrimitive
