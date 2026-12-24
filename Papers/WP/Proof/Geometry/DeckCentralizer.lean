import Papers.WP.Proof.Geometry.RealMatrixCentralizer
import Papers.WP.Proof.Geometry.SmallDisplacementCommute

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology
open Set Filter

namespace WP.Geometry.HyperbolicThin

/-- A nonidentity actual deck transformation is a nonscalar matrix, by
freeness of the original action rather than an effective-quotient assumption. -/
theorem nonscalar_of_nontrivial_deck (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (a : Γ) (ha : a ≠ 1) :
    (a : SL(2, ℝ)) 0 0 ≠ (a : SL(2, ℝ)) 1 1 ∨
    (a : SL(2, ℝ)) 0 1 ≠ 0 ∨ (a : SL(2, ℝ)) 1 0 ≠ 0 := by
  by_contra hn
  push Not at hn
  let g := Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ))
  have hg : 0 < g.det.val := by simp [g]
  have he : g • UpperHalfPlane.I = UpperHalfPlane.I :=
    (UpperHalfPlane.gl_smul_I_eq_I_iff_of_pos hg).mpr
      ⟨hn.1, by simp [g, hn.2.1, hn.2.2]⟩
  exact ha (IsCancelSMul.eq_one_of_smul (show a • UpperHalfPlane.I = UpperHalfPlane.I from he))

/-- Two actual deck elements commuting with the same nontrivial deck element
commute with each other. Discreteness is not required for this algebra fact. -/
theorem commute_of_common_nontrivial (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (a b c : Γ) (hb : b ≠ 1) (hba : Commute b a) (hbc : Commute b c) : Commute a c := by
  show a*c=c*a
  apply Subtype.ext
  apply Subtype.ext
  exact matrices_commute_of_common_nonscalar (b : SL(2, ℝ)).val
    (a : SL(2, ℝ)).val (c : SL(2, ℝ)).val (nonscalar_of_nontrivial_deck Γ b hb)
    (congrArg (fun g : Γ => (g : SL(2, ℝ)).val) hba.eq)
    (congrArg (fun g : Γ => (g : SL(2, ℝ)).val) hbc.eq)

/-- Actual commuting classes of nonidentity deck elements. Transitivity is
proved from real matrix centralizers, not supplied as new geometric data. -/
def nontrivialDeckCommuteSetoid (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] :
    Setoid {a : Γ // a ≠ 1} where
  r a b := Commute a.val b.val
  iseqv := ⟨fun a => Commute.refl a.val, fun h => h.symm,
    fun {a b c} hab hbc => commute_of_common_nontrivial Γ a.val b.val c.val b.property hab.symm hbc⟩

end WP.Geometry.HyperbolicThin
