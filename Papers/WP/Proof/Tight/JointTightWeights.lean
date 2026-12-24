import Papers.WP.Proof.Tight.JointTightTopology
import Papers.WP.Proof.Tight.JointTightAssigned
import Papers.WP.Proof.Local.ConnectedCutIndex.Weights

/-! Reinstating the free labels in the ordered cut groupoid. The count of
matchings includes vertex exchanges as well as every loop reversal. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightWeights
open External TightFilledStable TightAssigned WP.V5.ConnectedIndex
open scoped _root_.Classical ENNReal

variable {p n k : ℕ} (D : MulticurveCutData p k) (E : MulticurveCutData (p + n) k)
    (a : Fin n → Fin D.components)

def project (I : E.Isomorphism (extend D a)) : (fill E).Isomorphism D where
  vertexEquiv := I.vertexEquiv
  flip := I.flip
  genus_eq := I.genus_eq
  cusp_eq i := (I.cusp_eq (i.castAdd n)).trans (Fin.append_left _ _ _)
  edge_eq := I.edge_eq

def assign (J : (fill E).Isomorphism D) : Fin n → Fin D.components :=
  fun i => J.vertexEquiv (E.cuspVertex (i.natAdd p))

lemma assignment (I : E.Isomorphism (extend D a)) :
    assign D E (project D E a I) = a := by
  funext i
  exact (I.cusp_eq (i.natAdd p)).trans (Fin.append_right _ _ _)

def restore (J : (fill E).Isomorphism D) : E.Isomorphism (extend D (assign D E J)) where
  vertexEquiv := J.vertexEquiv
  flip := J.flip
  genus_eq := J.genus_eq
  cusp_eq i := by
    refine Fin.addCases ?_ ?_ i
    · intro b
      exact (J.cusp_eq b).trans (Fin.append_left _ _ _).symm
    intro b
    exact (Fin.append_right D.cuspVertex (assign D E J) b).symm
  edge_eq := J.edge_eq

def groupoid :
    (Σ a : Fin n → Fin D.components, E.Isomorphism (extend D a)) ≃ (fill E).Isomorphism D where
  toFun := fun m => project D E m.1 m.2
  invFun := fun J => ⟨assign D E J, restore D E J⟩
  left_inv := by
    rintro ⟨a, I⟩
    have h : ∀ (J : (fill E).Isomorphism D) (b : Fin n → Fin D.components)
        (K : E.Isomorphism (extend D b)), assign D E J = b →
        J.vertexEquiv = K.vertexEquiv → J.flip = K.flip →
        (⟨assign D E J, restore D E J⟩ :
          Σ a : Fin n → Fin D.components, E.Isomorphism (extend D a)) = ⟨b, K⟩ := by
      rintro J b K rfl hv hf
      exact congrArg (Sigma.mk _) (WP.V5.CutMatching.isomorphism_ext _ _ hv hf)
    exact h _ a I (assignment D E a I) rfl rfl
  right_inv _ := rfl

theorem weighted {m : ℕ} (B C : MulticurveCutData m k) (hc : C.ConnectedWithin Finset.univ)
    (v : ℝ≥0∞) : (∑' _ : B.Isomorphism C, v) =
      (C.orientationStabilizerIndex : ℝ≥0∞) * if Nonempty (B.Isomorphism C) then v else 0 := by
  let _ := WP.V5.MatchingNormalization.isomorphismFintype B C
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  split
  · next h => rw [connected_matching_card C hc B h.some]
  next h =>
    let _ : IsEmpty (B.Isomorphism C) := not_nonempty_iff.mp h
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, Nat.cast_zero, zero_mul, mul_zero]

theorem mass (hc : D.ConnectedWithin Finset.univ) (v : ℝ≥0∞) :
    (D.orientationStabilizerIndex : ℝ≥0∞) *
        (if Nonempty ((fill E).Isomorphism D) then v else 0) =
      ∑ a : Fin n → Fin D.components,
        ((extend D a).orientationStabilizerIndex : ℝ≥0∞) *
          if Nonempty (E.Isomorphism (extend D a)) then v else 0 := by
  rw [← weighted _ _ hc, ← (groupoid D E).tsum_eq, ENNReal.tsum_sigma', tsum_fintype]
  exact Finset.sum_congr rfl fun b _ => weighted E (extend D b) hc v

end WP.V5.GenuineChildCut.TightWeights
end
