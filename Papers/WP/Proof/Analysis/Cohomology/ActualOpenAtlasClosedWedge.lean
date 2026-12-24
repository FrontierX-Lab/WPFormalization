import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasWedge
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasCohomologyClasses

/-! The real shuffle wedge on the kernel of the actual chartwise exterior
differential, ready to pass to the homology quotient. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.Cohomology.OpenSmoothChartArrows

variable {ι A : Type} {d : ℕ} (C : OpenSmoothChartArrows ι A (Fin d → ℝ))

/-- The bilinear wedge of closed real forms in the arrow-invariant complex. -/
def closedWedge (p q : ℕ) :
    C.closedForms p →ₗ[ℝ] C.closedForms q →ₗ[ℝ] C.closedForms (p + q) :=
  LinearMap.mk₂ ℝ (fun α β => ⟨C.wedge α.val β.val,
      C.differential_wedge_eq_zero α.val β.val α.property β.property⟩)
    (fun α α' β => by
      apply Subtype.ext
      apply Subtype.ext
      funext i x
      change actualRealContinuousWedge p q (α.val.val i x + α'.val.val i x) (β.val.val i x) =
        actualRealContinuousWedge p q (α.val.val i x) (β.val.val i x) +
          actualRealContinuousWedge p q (α'.val.val i x) (β.val.val i x)
      rw [map_add, _root_.add_apply])
    (fun c α β => by
      apply Subtype.ext
      apply Subtype.ext
      funext i x
      change actualRealContinuousWedge p q (c • α.val.val i x) (β.val.val i x) =
        c • actualRealContinuousWedge p q (α.val.val i x) (β.val.val i x)
      rw [map_smul, _root_.smul_apply])
    (fun α β β' => by
      apply Subtype.ext
      apply Subtype.ext
      funext i x
      change actualRealContinuousWedge p q (α.val.val i x) (β.val.val i x + β'.val.val i x) =
        actualRealContinuousWedge p q (α.val.val i x) (β.val.val i x) +
          actualRealContinuousWedge p q (α.val.val i x) (β'.val.val i x)
      rw [map_add])
    (fun c α β => by
      apply Subtype.ext
      apply Subtype.ext
      funext i x
      change actualRealContinuousWedge p q (α.val.val i x) (c • β.val.val i x) =
        c • actualRealContinuousWedge p q (α.val.val i x) (β.val.val i x)
      rw [map_smul])

theorem closedWedge_val {p q : ℕ} (α : C.closedForms p) (β : C.closedForms q) :
    (C.closedWedge p q α β).val = C.wedge α.val β.val := rfl

private theorem closedForm_cast_val {p q : ℕ} (e : p = q) (α : C.closedForms p) :
    (e ▸ α : C.closedForms q).val = (e ▸ α.val : C.forms q) := by
  subst q
  rfl

/-- The actual closed-form wedge inherits the associative chartwise multiplication. -/
theorem closedWedge_assoc {p q r : ℕ} (α : C.closedForms p) (β : C.closedForms q)
    (γ : C.closedForms r) :
    (Nat.add_assoc p q r ▸ C.closedWedge (p + q) r (C.closedWedge p q α β) γ :
      C.closedForms (p + (q + r))) = C.closedWedge p (q + r) α (C.closedWedge q r β γ) := by
  apply Subtype.ext
  rw [C.closedForm_cast_val]
  exact C.wedge_assoc α.val β.val γ.val

/-- The grading sign acts on the original closed forms themselves. -/
theorem closedWedge_comm {p q : ℕ} (α : C.closedForms p) (β : C.closedForms q) :
    (Nat.add_comm p q ▸ C.closedWedge p q α β : C.closedForms (q + p)) =
      ((-1 : ℤˣ) ^ (q * p)) • C.closedWedge q p β α := by
  apply Subtype.ext
  rw [C.closedForm_cast_val]
  exact C.wedge_comm α.val β.val

/-- The constant real unit viewed as a closed form of degree zero. -/
def closedWedgeUnit : C.closedForms 0 := ⟨C.wedgeUnit, C.differential_wedgeUnit⟩

theorem closedWedgeUnit_right {n : ℕ} (α : C.closedForms n) :
    C.closedWedge n 0 α C.closedWedgeUnit = α :=
  Subtype.ext (C.wedgeUnit_right α.val)

end WP.Geometry.Cohomology.OpenSmoothChartArrows
