import Papers.WP.Proof.Tight.JointCuspRecover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReferencePair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-! The two ends of one seam have the same order-two period. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightParity

open WP.External WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.CuspLabels WP.V5.Local.MarkedReference
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
open scoped Real UpperHalfPlane MatrixGroups

abbrev Values := Multiplicative Real.Angle

def bit := Multiplicative.ofAdd (π : Real.Angle)

theorem bit_ne : bit ≠ 1 := by
  intro h
  exact Real.Angle.pi_ne_zero (congrArg Multiplicative.toAdd h)

theorem bit_inv : bit⁻¹ = bit := by
  exact congrArg Multiplicative.ofAdd Real.Angle.neg_coe_pi

variable {R : CofiniteSurfaceGroup} {n k : ℕ}

theorem pair (P : PeripheralSystem R.val n) (a b : Fin n) (h : a ≠ b) :
    ∃ f : Deck R.val →* Values, f (P.generator a) = bit ∧ f (P.generator b) = bit ∧
      ∀ t, a ≠ t → b ≠ t → f (P.generator t) = 1 := by
  obtain ⟨χ,hm,h₁,h₂,h₃⟩ := reference_pair_at (G := R) P a b h
  have hz : χ 1 = 0 := by
    have h' := hm 1 1
    rw [one_mul] at h'
    linarith
  let f : Deck R.val →* Values :=
    { toFun := fun x => Multiplicative.ofAdd ((χ x * π : ℝ) : Real.Angle)
      map_one' := by rw [hz, zero_mul, Real.Angle.coe_zero]; rfl
      map_mul' := fun x y => by rw [hm, add_mul, Real.Angle.coe_add]; rfl }
  have he (x) : f x = Multiplicative.ofAdd ((χ x * π : ℝ) : Real.Angle) := rfl
  refine ⟨f, by rw [he, h₁, one_mul]; rfl, ?_, fun t ha hb => ?_⟩
  · rcases h₂ with h₂|h₂
    · rw [he, h₂, one_mul]; rfl
    rw [he, h₂, neg_one_mul, Real.Angle.coe_neg, Real.Angle.neg_coe_pi]; rfl
  rw [he, h₃ t ha hb, zero_mul, Real.Angle.coe_zero]; rfl

def tag (i j : Fin k) : Values := if i = j then bit else 1

theorem tag_inv (i j : Fin k) : (tag i j)⁻¹ = tag i j := by
  unfold tag
  split
  · exact bit_inv
  exact inv_one

theorem local_pair (D : MulticurveCutData n k) (hD : D.components ≤ 1) (c : Fin D.components)
    (P : PeripheralSystem R.val (D.boundaryCount c)) (i : Fin k) :
    ∃ f : Deck R.val →* Values,
      (∀ s : {j : Fin n // D.cuspVertex j = c},
        f (P.generator (Fintype.equivFin (D.Boundary c) (.inl s))) = 1) ∧
      ∀ s : {j : Fin k × Fin 2 // D.edgeVertex j = c},
        f (P.generator (Fintype.equivFin (D.Boundary c) (.inr s))) = tag i s.val.1 := by
  classical
  let e := Fintype.equivFin (D.Boundary c)
  let p (u : Fin 2) : {j : Fin k × Fin 2 // D.edgeVertex j = c} :=
    ⟨(i,u), Fin.ext (by have ha := (D.edgeVertex (i,u)).isLt; have hb := c.isLt; omega)⟩
  have hne : e (.inr (p 0)) ≠ e (.inr (p 1)) := by
    intro h
    exact zero_ne_one (congrArg (fun v => v.val.2) (Sum.inr.inj (e.injective h)))
  obtain ⟨f,h₀,h₁,hz⟩ := pair (R := R) P _ _ hne
  refine ⟨f, fun s => hz _ (e.injective.ne (by simp)) (e.injective.ne (by simp)), ?_⟩
  rintro ⟨⟨j,u⟩,hj⟩
  by_cases h : i = j
  · subst j
    change f (P.generator (e (.inr (p u)))) = tag i i
    rw [tag, ite_eq_left rfl]
    fin_cases u
    · exact h₀
    exact h₁
  rw [tag, ite_eq_right h]
  apply hz <;> intro h' <;>
    exact h (congrArg (fun v => v.val.1) (Sum.inr.inj (e.injective h')))

end WP.V5.GenuineChildCut.TightParity
