import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasDeRham
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! The quotient of closed forms by exact forms computes the very same real
cohomology of the compatible chart complex. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory Category

namespace WP.Geometry.Cohomology.OpenSmoothChartArrows

variable {ι A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (C : OpenSmoothChartArrows ι A E)

private def precedingDifferential : (n : ℕ) → C.forms (n - 1) →ₗ[ℝ] C.forms n
  | 0 => 0
  | n + 1 => C.differential n

private def degreeComplex (n : ℕ) : ShortComplex (ModuleCat ℝ) :=
  ShortComplex.mk (ModuleCat.ofHom (C.precedingDifferential n))
    (ModuleCat.ofHom (C.differential n)) (by
      cases n with
      | zero => simp [precedingDifferential]
      | succ n =>
        apply ModuleCat.hom_ext
        exact C.differential_comp_eq_zero n)

/-- Actual exact forms sit inside closed forms via the preceding differential.
In degree zero the preceding differential is zero. -/
def exactForms (n : ℕ) : Submodule ℝ (LinearMap.ker (C.differential n)) :=
  LinearMap.range (C.degreeComplex n).moduleCatToCycles

@[simp] theorem exactForms_zero : C.exactForms 0 = ⊥ := by
  apply LinearMap.range_eq_bot.mpr
  ext α
  rfl

theorem exactForms_succ (n : ℕ) :
    C.exactForms (n + 1) = LinearMap.range
      ((C.differential n).codRestrict (LinearMap.ker (C.differential (n + 1))) fun form =>
        DFunLike.congr_fun (C.differential_comp_eq_zero n) form) :=
  rfl

private theorem upPrev (n : ℕ) : (ComplexShape.up ℕ).prev n = n - 1 := by
  cases n with
  | zero =>
    apply ComplexShape.prev_eq_self'
    intro k hk
    change k + 1 = 0 at hk
    omega
  | succ n =>
    exact (ComplexShape.up ℕ).prev_eq' (ComplexShape.up_mk n (n + 1) rfl)

private theorem deRham_preceding (n : ℕ) :
    C.deRham.d (n - 1) n = ModuleCat.ofHom (C.precedingDifferential n) := by
  cases n with
  | zero =>
    change C.deRham.d 0 0 = 0
    exact C.deRham.shape 0 0 (by
      intro h
      change 0 + 1 = 0 at h
      omega)
  | succ n =>
    change C.deRham.d n (n + 1) = ModuleCat.ofHom (C.differential n)
    exact CochainComplex.of_d (fun k => ModuleCat.of ℝ (C.forms k))
      (fun k => ModuleCat.ofHom (C.differential k)) n

private def degreeComplexIso (n : ℕ) :
    C.deRham.sc' (n - 1) n (n + 1) ≅ C.degreeComplex n :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      change 𝟙 _ ≫ ModuleCat.ofHom (C.precedingDifferential n) =
        C.deRham.d (n - 1) n ≫ 𝟙 _
      rw [id_comp, comp_id, C.deRham_preceding])
    (by
      change 𝟙 _ ≫ ModuleCat.ofHom (C.differential n) = C.deRham.d n (n + 1) ≫ 𝟙 _
      rw [id_comp, comp_id]
      exact (CochainComplex.of_d (fun k => ModuleCat.of ℝ (C.forms k))
        (fun k => ModuleCat.ofHom (C.differential k)) n).symm)

/-- The exact closed-form quotient is canonically linearly equivalent to the
homology object already assigned to each degree of the chart complex. -/
def cohomologyQuotientEquiv (n : ℕ) :
    C.cohomology n ≃ₗ[ℝ] (LinearMap.ker (C.differential n) ⧸ C.exactForms n) :=
  ((C.deRham.homologyIsoSc' (n - 1) n (n + 1) (upPrev n)
      ((ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk n (n + 1) rfl))) ≪≫
    ShortComplex.homologyMapIso (C.degreeComplexIso n) ≪≫
    (C.degreeComplex n).moduleCatHomologyIso).toLinearEquiv

end WP.Geometry.Cohomology.OpenSmoothChartArrows
