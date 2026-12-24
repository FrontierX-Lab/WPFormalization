import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutPrimitiveChamberIncidence
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRelativeChamberMarkingAction

/-! An oriented original parent marking restricts to the exact original
labelled marked action on each genuine child. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN

variable (Γ : SurfaceGroup) {r : ℕ} (cut : Fin r → PSLAxis Γ) (hS : IsSimpleCut Γ cut)
  (f : MulAut (Deck Γ)) (E : Vertex Γ cut ≃ Vertex Γ cut)
  (hE : ∀ (g : Deck Γ) (v : Vertex Γ cut), E (g • v) = f g • E v)
  (δ : Fin r → Deck Γ) (v : Vertex Γ cut) (e : Deck Γ) (he : E v = e • v)

local notation "H" => componentStabilizer Γ cut v

include hS in
private theorem original_relative_marking_parent_cusp
    {n : ℕ} (P₀ : PeripheralSystem Γ n) (hLabel : PreservesPeripheralLabels P₀ f)
    (p : H) (j : Fin n) (hp : pslConjugateOrInverse (P₀.generator j) p.val) :
    ∃ c : H, originalRelativeChamberMarking Γ cut f E hE v e he p = c * p * c⁻¹ := by
  obtain ⟨b,hb⟩ := hLabel j
  obtain ⟨a,ha | ha⟩ := hp
  · have hP : IsParabolicPSL (p.val : PSL2) :=
      (P₀.complete p.val).mpr ⟨j,a,1,one_ne_zero,by simpa only [zpow_one] using ha⟩
    apply originalRelativeChamberMarking_cusp_in_chamber Γ cut f E hE v e he hS p hP (f a * b * a⁻¹)
    rw [ha,map_mul,map_mul,map_inv,hb]
    group
  · have hP : IsParabolicPSL (p.val : PSL2) :=
      (P₀.complete p.val).mpr
        ⟨j,a,-1,neg_ne_zero.mpr one_ne_zero,by simpa only [zpow_neg_one] using ha⟩
    apply originalRelativeChamberMarking_cusp_in_chamber Γ cut f E hE v e he hS p hP (f a * b * a⁻¹)
    rw [ha,map_mul,map_mul,map_inv,map_inv,hb]
    group

include hS in
/-- The genuine relative deck action preserves every original labelled
child peripheral, whether it is an original cusp or a new physical cuff. -/
theorem original_relative_chamber_marking_preserves_labels
    {n₀ : ℕ} (P₀ : PeripheralSystem Γ n₀) (hLabel : PreservesPeripheralLabels P₀ f)
    (hWord : ∀ i, f (cut i).deck = δ i * (cut i).deck * (δ i)⁻¹)
    (hSide : ∀ i d, (orderedLiftedWall Γ cut i d).val ⊆ frontier (componentRegion Γ cut v) →
      E v = (f d * δ i * d⁻¹) • v)
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (J : Deck R.val ≃* H)
    (hWords : ∀ i,
      (∃ j, pslConjugateOrInverse (P₀.generator j) (J (P.generator i)).val) ∨
      (∃ j, pslConjugateOrInverse (cut j).deck (J (P.generator i)).val)) :
    PreservesPeripheralLabels P
      ((J.trans (originalRelativeChamberMarking Γ cut f E hE v e he)).trans J.symm) := by
  intro i
  let p := J (P.generator i)
  have h :
      ∃ d : H, originalRelativeChamberMarking Γ cut f E hE v e he p = d * p * d⁻¹ := by
    obtain ⟨j,hj⟩ | ⟨j,hj⟩ := hWords i
    · exact original_relative_marking_parent_cusp Γ cut hS f E hE v e he P₀ hLabel p j hj
    · exact originalRelativeChamberMarking_axial_in_chamber Γ cut f E hE δ v e he hWord
        hSide p j hj
  obtain ⟨d,hd⟩ := h
  refine ⟨J.symm d,J.injective ?_⟩
  simp only [MulEquiv.trans_apply,map_mul,map_inv,J.apply_symm_apply]
  exact hd

include hS in
/-- The relative deck marking belongs to the full original geometric
child marking group with its actual positive peripheral classes. -/
theorem original_relative_chamber_marking_geometric
    {n₀ : ℕ} (P₀ : PeripheralSystem Γ n₀) (hLabel : PreservesPeripheralLabels P₀ f)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hDeck : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z)
    (hWord : ∀ i, f (cut i).deck = δ i * (cut i).deck * (δ i)⁻¹)
    (hSide : ∀ i d, (orderedLiftedWall Γ cut i d).val ⊆ frontier (componentRegion Γ cut v) →
      E v = (f d * δ i * d⁻¹) • v)
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (J : Deck R.val ≃* H) (K : ℍ ≃ₜ ℍ) (hK : IsotopicToIdentity K)
    (hJ : ∀ (g : Deck R.val) (z : ℍ), K ((g : PSL2) • z) = ((J g).val : PSL2) • K z)
    (hWords : ∀ i,
      (∃ j, pslConjugateOrInverse (P₀.generator j) (J (P.generator i)).val) ∨
      (∃ j, pslConjugateOrInverse (cut j).deck (J (P.generator i)).val)) :
    GeometricMarkingChange P
      ((J.trans (originalRelativeChamberMarking Γ cut f E hE v e he)).trans J.symm) :=
  originalRelativeChamberMarking_geometric_of_labels Γ cut v f E hE e he F hF hDeck P J K hK hJ
    (original_relative_chamber_marking_preserves_labels Γ cut hS f E hE δ v e he P₀ hLabel hWord
      hSide P J hWords)

end WP.V5.Local.CutTree
