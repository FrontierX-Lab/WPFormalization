import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointMoments

/-! The nef intersection calculus in genus two on the given realization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

open WP.External WP.NefFoundations

theorem genus_two_strict (k : ℕ) (hk : 1 ≤ k) (hd : k < 4) :
    0 < genusTwoValue (k-1) ∧ 0 < genusTwoValue k ∧
      genusTwoValue (k-1) * genusTwoValue (k+1) < genusTwoValue k ^ 2 := by
  interval_cases k <;> norm_num [genusTwoValue, row]

theorem genus_two_cone (D : DMClasses.{0} 2 1)
    (h : ∀ k, k ≤ 4 → moment D k = genusTwoValue k) :
    MixedMinors (dimension 2 1) (moment D) := by
  change MixedMinors 4 _
  apply mixedMinors_of_adjacent
  intro k hk hd
  rw [h _ (by omega), h k hd.le, h (k+1) hd]
  obtain ⟨hx, hy, hz⟩ := genus_two_strict k hk hd
  exact ⟨hx.le, hy, hz.le⟩

def genusTwoRealization {P : PsiTheory} (J : IntersectionRealization.{0} P) :
    OnePointNefRealization.{0} P 2 where
  realization := J
  calculus := {
    Nef := twoClassCone ((J.classes 2 1).kappa₁) ((J.classes 2 1).psi 0)
    teissier := fun _ _ ha hb =>
      teissier_of_degreeRow _ _ _ (genus_two_cone _ (realized_row J)) ha hb }
  psi_nef := ⟨0,1,le_rfl,zero_le_one,by simp⟩
  kappa_nef := ⟨1,0,zero_le_one,le_rfl,by simp⟩

theorem genusTwoRealization_eq {P : PsiTheory} (J : IntersectionRealization.{0} P) :
    (genusTwoRealization J).realization = J := rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint
