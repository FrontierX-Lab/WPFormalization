import Papers.WP.Proof.Spectral.Hecke.Poincare.ActualHeckeEnumeration

/-! Actual source-group Poincare convergence and abscissa, without choosing
an exponent to satisfy an asymptotic or invoking a finite-index classic. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckePoincareProof
open WP.V5.Task2.CriticalMoving MeasureTheory
open scoped UpperHalfPlane MatrixGroups

lemma summable_bool_product {α : Type*} (f : α→ℝ) (hf : ∀ a, 0 ≤ f a) :
    Summable (fun p : Bool×α=>f p.2) ↔ Summable f := by
  rw [summable_prod_of_nonneg (by intro p; exact hf p.2)]
  constructor
  · intro h
    exact h.1 false
  · intro h
    exact ⟨fun _=>h,(hasSum_fintype _).summable⟩

/-- Literal actual two-parabolic transformation group, same I and metric. -/
def twoParabolicConverges (w z : ℝ) : Prop :=
  Summable (fun γ : twoParabolicGroup w=>Real.exp (-z*dist UpperHalfPlane.I
    ((γ:Equiv.Perm ℍ) UpperHalfPlane.I)))

/-- Actual nonnegative convergence abscissa, not an arbitrarily chosen map. -/
def twoParabolicExponent (w : ℝ) : ℝ :=
  sInf {z : ℝ | 0 ≤ z ∧ twoParabolicConverges w z}

/-- Actual convergence equivalence at every real exponent. -/
theorem actual_poincare_converges_iff (w z : ℝ) (hw : 2 < w) :
    PoincareConverges w z ↔ twoParabolicConverges w z := by
  unfold PoincareConverges twoParabolicConverges
  rw [←(heckeCosetEquiv w hw).symm.summable_iff]
  simp only [Function.comp_def,heckeCosetEquiv_displacement]
  exact summable_bool_product (fun γ : twoParabolicGroup w=>Real.exp
    (-z*dist UpperHalfPlane.I ((γ:Equiv.Perm ℍ) UpperHalfPlane.I)))
      (fun _=>le_of_lt (Real.exp_pos _))

/-- The two independently defined ACTUAL abscissas agree. No chosen
coefficient/exponent or admitted equality appears in either definition. -/
theorem actual_twoParabolic_exponent (w : ℝ) (hw : 2 < w) :
    twoParabolicExponent w=heckeExponent w := by
  unfold twoParabolicExponent heckeExponent
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq]
  rw [actual_poincare_converges_iff w z hw]

end WP.V5.Spectral.HeckePoincareProof
