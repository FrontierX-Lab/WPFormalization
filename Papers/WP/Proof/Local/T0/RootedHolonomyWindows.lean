import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.Algebra.Group.Subgroup.Map

/-! v5 App. T, unimodularity proof: the ACTUAL PSL₂(ℝ) primitive window and its
quantitative conjugation formula. No existence or finiteness of the local WP law
is assumed or asserted here. In particular this is not the old free SL-lift model. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.V5.RootedHolonomy

abbrev G := PSL(2, ℝ)

/-- The standard PSL action descends the original Möbius action through its center. -/
instance : MulAction G ℍ := MulAction.compHom ℍ Matrix.ProjectiveSpecialLinearGroup.toPGL

@[simp] theorem psl_mk_smul (g : SL(2, ℝ)) (z : ℍ) : (g : G) • z = g • z := rfl

/-- The action used by the paper is on the actual Poincaré metric. -/
instance : IsIsometricSMul G ℍ := ⟨fun g => by
  refine Quotient.inductionOn g ?_
  intro a
  exact isometry_smul ℍ a⟩

/-- Proper positive powers are tested INSIDE the original subgroup. -/
def PrimitiveIn (Γ : Subgroup G) (a : G) : Prop :=
  a ∈ Γ ∧ a ≠ 1 ∧ ∀ b ∈ Γ, ∀ n : ℕ, 2 ≤ n → b ^ n ≠ a

/-- The support of Q_R, with both orientations and primitive parabolics retained. -/
def primitiveWindow (Γ : Subgroup G) (R : ℝ) : Set G :=
  {a | PrimitiveIn Γ a ∧ dist UpperHalfPlane.I (a • UpperHalfPlane.I) ≤ R}

/-- Frame change is the literal subgroup h⁻¹Γh. -/
def frameConjugate (Γ : Subgroup G) (h : G) : Subgroup G :=
  Γ.map (MulAut.conj h⁻¹).toMonoidHom

lemma primitive_map_equiv (Γ : Subgroup G) (e : G ≃* G) (a : G) :
    PrimitiveIn (Γ.map e.toMonoidHom) (e a) ↔ PrimitiveIn Γ a := by
  constructor
  · rintro ⟨ha, hne, hp⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa using ha
    · intro h
      apply hne
      simp [h]
    · intro b hb n hn hpow
      apply hp (e b) (by simpa using hb) n hn
      simpa only [← map_pow] using congrArg e hpow
  · rintro ⟨ha, hne, hp⟩
    refine ⟨by simpa using ha, ?_, ?_⟩
    · intro h
      exact hne (e.injective (h.trans e.map_one.symm))
    · intro b hb n hn hpow
      have hb' : e.symm b ∈ Γ := Subgroup.mem_map_equiv.mp hb
      apply hp (e.symm b) hb' n hn
      have h := congrArg e.symm hpow
      simpa only [map_pow, e.symm_apply_apply] using h

/-- The exact displacement enlargement in App. T; no thick-part restriction. -/
theorem displacement_conjugate_le (h a : G) (o : ℍ) :
    dist o ((h⁻¹ * a * h) • o) ≤ dist o (a • o) + 2 * dist o (h • o) := by
  have hh : dist o ((h⁻¹ * a * h) • o) = dist (h • o) (a • (h • o)) := by
    rw [← (isometry_smul ℍ h).dist_eq]
    simp only [mul_smul, smul_inv_smul]
  rw [hh]
  calc
    _ ≤ dist (h • o) o + dist o (a • (h • o)) := dist_triangle _ _ _
    _ ≤ dist (h • o) o + (dist o (a • o) + dist (a • o) (a • (h • o))) :=
      by linarith [dist_triangle o (a • o) (a • (h • o))]
    _ = dist o (a • o) + 2 * dist o (h • o) := by
      rw [(isometry_smul ℍ a).dist_eq, dist_comm (h • o) o]
      ring

lemma displacement_inv (h : G) (o : ℍ) : dist o (h⁻¹ • o) = dist o (h • o) := by
  rw [← (isometry_smul ℍ h).dist_eq]
  simp only [smul_inv_smul, dist_comm]

/-- FULL configuration-support formula: frame-conjugated windows are obtained by
filtering one explicitly enlarged original window and conjugating its actual atoms. -/
theorem primitiveWindow_frameConjugate (Γ : Subgroup G) (h : G) (R : ℝ) :
    primitiveWindow (frameConjugate Γ h) R =
    (fun a => h⁻¹ * a * h) ''
      {a ∈ primitiveWindow Γ (R + 2 * dist UpperHalfPlane.I (h • UpperHalfPlane.I)) |
        dist UpperHalfPlane.I ((h⁻¹ * a * h) • UpperHalfPlane.I) ≤ R} := by
  ext b
  constructor
  · rintro ⟨hb, hd⟩
    let a := h * b * h⁻¹
    have he : h⁻¹ * a * h = b := by simp [a, mul_assoc]
    have ha : PrimitiveIn Γ a := (primitive_map_equiv Γ (MulAut.conj h⁻¹) a).mp
      (by simpa only [frameConjugate, MulAut.conj_apply, inv_inv, he] using hb)
    refine ⟨a, ⟨⟨ha, ?_⟩, ?_⟩, ?_⟩
    · have bound := displacement_conjugate_le h⁻¹ b UpperHalfPlane.I
      simp only [inv_inv, displacement_inv] at bound
      change dist UpperHalfPlane.I (a • UpperHalfPlane.I) ≤ _ at bound
      linarith
    · simpa only [he] using hd
    · exact he
  · rintro ⟨a, ⟨⟨ha, _⟩, hd⟩, rfl⟩
    refine ⟨?_, hd⟩
    simpa only [frameConjugate, MulAut.conj_apply, inv_inv] using
      (primitive_map_equiv Γ (MulAut.conj h⁻¹) a).mpr ha

end WP.V5.RootedHolonomy
