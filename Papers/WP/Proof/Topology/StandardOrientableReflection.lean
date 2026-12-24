import Papers.WP.Proof.Topology.StandardOrientableModel

/-! Reflection of the actual normalized orientable polygon, with its
original side identifications and genuine free boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Complex
open LeanEval.Topology.ClassificationOfSurfaces
open WP.Topology.CanonicalOrientableBoundary
open scoped ComplexConjugate

namespace WP.Topology.StandardOrientable

def seamTurn (g b : ℕ) : ℝ := (4 * g : ℝ) / (4 * g + 3 * b)

/-- The literal real reflection in the diameter through the two block seams. -/
def polygonPlaneReflection (g b : ℕ) : ℂ ≃ₜ ℂ := by
  let u := Real.fourierChar (seamTurn g b)
  let f (z : ℂ) := (u : ℂ) * conj z
  have hInv (z : ℂ) : f (f z) = z := by
    dsimp only [f]
    rw [map_mul,starRingEnd_self_apply,← Circle.coe_inv_eq_conj,← mul_assoc,
      ← Circle.coe_mul,mul_inv_cancel,Circle.coe_one,one_mul]
  have hCont : Continuous f := continuous_const.mul Complex.continuous_conj
  exact ⟨⟨f,f,hInv,hInv⟩,hCont,hCont⟩

theorem polygonPlaneReflection_apply (g b : ℕ) (z : ℂ) :
    polygonPlaneReflection g b z = (Real.fourierChar (seamTurn g b) : ℂ) * conj z := rfl

private theorem polygonPlaneReflection_norm (g b : ℕ) (z : ℂ) :
    ‖polygonPlaneReflection g b z‖ = ‖z‖ := by
  rw [polygonPlaneReflection_apply,norm_mul,Circle.norm_coe,Complex.norm_conj,one_mul]

/-- The reflection of the original closed polygon disk. -/
def polygonDiskReflection (g b : ℕ) : ClosedUnitDisc ≃ₜ ClosedUnitDisc :=
  (polygonPlaneReflection g b).subtype (fun z => by
    simpa only [Metric.mem_closedBall,dist_zero_right,polygonPlaneReflection_norm])

private theorem polygonDiskReflection_involutive (g b : ℕ) (z : ClosedUnitDisc) :
    polygonDiskReflection g b (polygonDiskReflection g b z) = z :=
  Subtype.ext ((polygonPlaneReflection g b).symm_apply_apply z.val)

private theorem polygonDiskReflection_boundary (g b : ℕ) (t : ℝ) :
    polygonDiskReflection g b (ClosedUnitDisc.bdyPtOfReal t) =
      ClosedUnitDisc.bdyPtOfReal (seamTurn g b - t) := by
  apply Subtype.ext
  change polygonPlaneReflection g b (Real.fourierChar t : ℂ) =
    (Real.fourierChar (seamTurn g b - t) : ℂ)
  rw [polygonPlaneReflection_apply,← Circle.coe_inv_eq_conj,← Circle.coe_mul]
  apply congrArg (fun z : Circle => (z : ℂ))
  rw [Real.fourierChar_apply',Real.fourierChar_apply',Real.fourierChar_apply']
  rw [mul_sub,sub_eq_add_neg,Circle.exp_add,Circle.exp_neg]

private theorem side_rev_cast {n : ℕ} (i : Fin n) :
    (i.rev : ℝ) = n - 1 - (i : ℝ) := by
  have h : i.rev.val + 1 + i.val = n := by simp only [Fin.val_rev]; omega
  have hR : (i.rev : ℝ) + 1 + (i : ℝ) = n := by exact_mod_cast h
  linarith

private theorem polygonReflection_preserves_generators (g b : ℕ) (hvalid : 1 ≤ g ∨ 1 ≤ b)
    {x y : ClosedUnitDisc} (hxy : OrientableRel g b x y) :
    Relation.EqvGen (OrientableRel g b) (polygonDiskReflection g b x) (polygonDiskReflection g b y) := by
  let D : ℝ := 4 * g + 3 * b
  have hD : D ≠ 0 := by
    have : 0 < (4 * g + 3*b : ℕ) := by omega
    change 4 * (g : ℝ) + 3 * (b : ℝ) ≠ 0
    exact_mod_cast this.ne'
  have ht : seamTurn g b = 4 * g / D := rfl
  cases hxy with
  | a t i =>
    rw [polygonDiskReflection_boundary,polygonDiskReflection_boundary,ht]
    have h₀ : 4 * (g : ℝ) / D - (4 * (i : ℝ) + t) / D =
        (4 * (i.rev : ℝ) + 4 - t) / D := by rw [← sub_div,side_rev_cast]; ring
    have h₁ : 4 * (g : ℝ) / D - (4 * (i : ℝ) + 3 - t) / D =
        (4 * (i.rev : ℝ) + 1 + t) / D := by rw [← sub_div,side_rev_cast]; ring
    change Relation.EqvGen (OrientableRel g b)
      (ClosedUnitDisc.bdyPtOfReal (4 * (g : ℝ) / D - (4 * (i : ℝ) + t) / D))
      (ClosedUnitDisc.bdyPtOfReal (4 * (g : ℝ) / D - (4 * (i : ℝ) + 3 - t) / D))
    rw [h₀,h₁]
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (OrientableRel.b t i.rev))
  | b t i =>
    rw [polygonDiskReflection_boundary,polygonDiskReflection_boundary,ht]
    have h₀ : 4 * (g : ℝ) / D - (4 * (i : ℝ) + 1 + t) / D =
        (4 * (i.rev : ℝ) + 3 - t) / D := by rw [← sub_div,side_rev_cast]; ring
    have h₁ : 4 * (g : ℝ) / D - (4 * (i : ℝ) + 4 - t) / D =
        (4 * (i.rev : ℝ) + t) / D := by rw [← sub_div,side_rev_cast]; ring
    change Relation.EqvGen (OrientableRel g b)
      (ClosedUnitDisc.bdyPtOfReal (4 * (g : ℝ) / D - (4 * (i : ℝ) + 1 + t) / D))
      (ClosedUnitDisc.bdyPtOfReal (4 * (g : ℝ) / D - (4 * (i : ℝ) + 4 - t) / D))
    rw [h₀,h₁]
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (OrientableRel.a t i.rev))
  | c t i =>
    rw [polygonDiskReflection_boundary,polygonDiskReflection_boundary,ht]
    have h₀ : 4 * (g : ℝ) / D - -(3 * (i : ℝ) + t) / D =
        -(3 * (i.rev : ℝ) + 3 - t) / D + (1 : ℤ) := by
      rw [← sub_div,side_rev_cast]
      dsimp [D] at hD ⊢
      push_cast
      field_simp
      ring
    have h₁ : 4 * (g : ℝ) / D - -(3 * (i : ℝ) + 3 - t) / D =
        -(3 * (i.rev : ℝ) + t) / D + (1 : ℤ) := by
      rw [← sub_div,side_rev_cast]
      dsimp [D] at hD ⊢
      push_cast
      field_simp
      ring
    change Relation.EqvGen (OrientableRel g b)
      (ClosedUnitDisc.bdyPtOfReal (4 * (g : ℝ) / D - -(3 * (i : ℝ) + t) / D))
      (ClosedUnitDisc.bdyPtOfReal (4 * (g : ℝ) / D - -(3 * (i : ℝ) + 3 - t) / D))
    rw [h₀,h₁,ClosedUnitDisc.bdyPtOfReal_add_int,ClosedUnitDisc.bdyPtOfReal_add_int]
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (OrientableRel.c t i.rev))

private def polygonQuotientReflection (g b : ℕ) (hvalid : 1 ≤ g ∨ 1 ≤ b) :
    Quot (OrientableRel g b) ≃ₜ Quot (OrientableRel g b) := by
  let e := polygonDiskReflection g b
  let f : Quot (OrientableRel g b) → Quot (OrientableRel g b) :=
    Quot.lift (fun x => Quot.mk _ (e x)) (fun _ _ h =>
      Quot.eqvGen_sound (polygonReflection_preserves_generators g b hvalid h))
  have hInvol (q : Quot (OrientableRel g b)) : f (f q) = q := by
    induction q using Quot.inductionOn with
    | _ x =>
      change Quot.mk _ (e (e x)) = Quot.mk _ x
      rw [polygonDiskReflection_involutive]
  have hCont : Continuous f := continuous_quot_lift _ (continuous_quot_mk.comp e.continuous)
  exact ⟨⟨f,f,hInvol,hInvol⟩,hCont,hCont⟩

private theorem polygonQuotientReflection_apply (g b : ℕ) (hvalid : 1 ≤ g ∨ 1 ≤ b)
    (z : ClosedUnitDisc) :
    polygonQuotientReflection g b hvalid (Quot.mk _ z) = Quot.mk _ (polygonDiskReflection g b z) := rfl

private theorem polygonQuotientReflection_freeArc (g b : ℕ) (hvalid : 1 ≤ g ∨ 1 ≤ b)
    (i : Fin b) (t : unitInterval) :
    polygonQuotientReflection g b hvalid (freeArc g b i t) =
      freeArc g b i.rev ⟨1 - t,by constructor <;> linarith [t.property.1,t.property.2]⟩ := by
  rw [freeArc_formula,polygonQuotientReflection_apply,polygonDiskReflection_boundary,freeArc_formula]
  apply congrArg (Quot.mk (OrientableRel g b))
  rw [seamTurn,← sub_div,side_rev_cast]
  have h : (4 * g + 3*b : ℕ) ≠ 0 := by omega
  have hD : 4 * (g : ℝ) + 3 * (b : ℝ) ≠ 0 := by exact_mod_cast h
  have ht : 4 * (g : ℝ) - (4 * g + 3 * (i : ℝ) + 1 + t) =
      (4 * g + 3 * ((b : ℝ) - 1 - i) + 1 + (1 - t)) - (4 * g + 3 * b) := by ring
  rw [ht,sub_div,div_self hD]
  simpa only [Int.cast_neg,Int.cast_one,sub_eq_add_neg] using
    (ClosedUnitDisc.bdyPtOfReal_add_int
      ((4 * (g : ℝ) + 3 * ((b : ℝ)-1-i) + 1 + (1-t)) / (4 * g + 3 * b)) (-1))

private theorem polygonQuotientReflection_freeSide (g b : ℕ) (hvalid : 1 ≤ g ∨ 1 ≤ b)
    (q : Quot (OrientableRel g b)) :
    q ∈ freeSideSet g b ↔ polygonQuotientReflection g b hvalid q ∈ freeSideSet g b := by
  have h (q : Quot (OrientableRel g b)) (hq : q ∈ freeSideSet g b) :
      polygonQuotientReflection g b hvalid q ∈ freeSideSet g b := by
    obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hq
    rw [polygonQuotientReflection_freeArc]
    exact mem_iUnion.mpr ⟨i.rev,mem_range_self _⟩
  refine ⟨h q,fun hq => ?_⟩
  exact (polygonQuotientReflection g b hvalid).symm_apply_apply q ▸ h _ hq

/-- Reflection on the true standard surface, preserving its original free boundary. -/
def polygonModelReflection (g b : ℕ) (hvalid : 1 ≤ g ∨ 1 ≤ b) : model g b ≃ₜ model g b :=
  let e := orientableModelHomeomorph g b hvalid
  e.trans ((polygonQuotientReflection g b hvalid).trans e.symm)

theorem polygonModelReflection_boundary (g b : ℕ) (hvalid : 1 ≤ g ∨ 1 ≤ b) (q : model g b) :
    q ∈ boundary g b ↔ polygonModelReflection g b hvalid q ∈ boundary g b := by
  rw [orientableModel_boundary g b hvalid,orientableModel_boundary g b hvalid]
  change _ ↔ (orientableModelHomeomorph g b hvalid)
    ((orientableModelHomeomorph g b hvalid).symm
      (polygonQuotientReflection g b hvalid (orientableModelHomeomorph g b hvalid q))) ∈ freeSideSet g b
  rw [Homeomorph.apply_symm_apply]
  exact polygonQuotientReflection_freeSide g b hvalid _

/-- The actual polygon reflection acts by the explicit plane reflection
on every disk representative, including an open neighborhood of its center. -/
theorem polygonModelReflection_representative (g b : ℕ) (hvalid : 1 ≤ g ∨ 1 ≤ b)
    (z : ClosedUnitDisc) :
    polygonModelReflection g b hvalid ((orientableModelHomeomorph g b hvalid).symm (Quot.mk _ z)) =
      (orientableModelHomeomorph g b hvalid).symm (Quot.mk _ (polygonDiskReflection g b z)) := by
  change (orientableModelHomeomorph g b hvalid).symm
    (polygonQuotientReflection g b hvalid ((orientableModelHomeomorph g b hvalid)
      ((orientableModelHomeomorph g b hvalid).symm (Quot.mk _ z)))) = _
  rw [Homeomorph.apply_symm_apply,polygonQuotientReflection_apply]

end WP.Topology.StandardOrientable
