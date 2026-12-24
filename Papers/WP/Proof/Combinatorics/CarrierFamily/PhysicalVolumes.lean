import Papers.WP.Proof.Combinatorics.CarrierFamily.SourceEquations

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
universe u v
namespace WP.V5.Stage1.CarrierFamily
open WP.External WP.V5.Stage1.CarrierCut WP.V5.Stage1.GraphLabels WP.Task2.CoefficientsWindows
open scoped BigOperators
variable {n r : ℕ} (D : MulticurveCutData n r)

lemma actual_component_volume (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (q : Fin D.components) (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hs : Stable (D.genus q) (D.boundaryCount q)) :
    wpVolume G (D.genus q) (D.boundaryCount q) (D.boundaryLengths x q)=
      wpVolume G (D.genus q) (cuspCount D q+slotCount D q)
        (extendBoundaryLengths (cuspCount D q+slotCount D q)
          (CutBoundary.physicalSlotLengths D q (sideLab D q) x)) := by
  have he := CutBoundary.actual_cut_component_volume P G D q (sideLab D q) x hx hs
  change _=wpVolume G (D.genus q) (slotCount D q+cuspCount D q)
    (extendBoundaryLengths (slotCount D q+cuspCount D q)
      (CutBoundary.physicalSlotLengths D q (sideLab D q) x)) at he
  have hc := congrArg (fun N : ℕ => wpVolume G (D.genus q) N
    (extendBoundaryLengths N (CutBoundary.physicalSlotLengths D q (sideLab D q) x)))
      (Nat.add_comm (slotCount D q) (cuspCount D q))
  exact he.trans hc

lemma carrier_product_actual (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (U : Finset (Fin D.components)) (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hs : ∀ v, Stable (D.genus v) (D.boundaryCount v)) :
    carrierVolumeProduct P G (genera D U) (cusps D U) (slots D U) (lengths D U x)=
      ∏ v ∈ U, wpVolume G (D.genus v) (D.boundaryCount v) (D.boundaryLengths x v) := by
  calc
    _ = ∏ i : Fin U.card, wpVolume G (D.genus (enumeration D U i).val)
        (D.boundaryCount (enumeration D U i).val) (D.boundaryLengths x (enumeration D U i).val) := by
      unfold carrierVolumeProduct
      apply Finset.prod_congr rfl
      intro i _
      exact (actual_component_volume D P G _ x hx (hs _)).symm
    _ = _ := prod_dataOn D U (fun q => wpVolume G (D.genus q) (D.boundaryCount q) (D.boundaryLengths x q))

lemma exterior_product_actual (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (U : Finset (Fin D.components)) (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hs : ∀ v, Stable (D.genus v) (D.boundaryCount v)) :
    exteriorVolumeProduct P G (genera D U) (slots D U) (cusps D U) (lengths D U x)=
      ∏ v ∈ U, wpVolume G (D.genus v) (D.boundaryCount v) (D.boundaryLengths x v) := by
  calc
    _ = ∏ i : Fin U.card, wpVolume G (D.genus (enumeration D U i).val)
        (D.boundaryCount (enumeration D U i).val) (D.boundaryLengths x (enumeration D U i).val) := by
      unfold exteriorVolumeProduct
      apply Finset.prod_congr rfl
      intro i _
      have he := actual_component_volume D P G (enumeration D U i).val x hx (hs _)
      rw [Nat.add_comm (cuspCount D _) (slotCount D _)] at he
      exact he.symm
    _ = _ := prod_dataOn D U (fun q => wpVolume G (D.genus q) (D.boundaryCount q) (D.boundaryLengths x q))

lemma normalized_carrier_product_actual (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (U : Finset (Fin D.components)) (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hs : ∀ v, Stable (D.genus v) (D.boundaryCount v)) :
    normalizedCarrierVolumeProduct P G (genera D U) (cusps D U) (slots D U) (lengths D U x)=
      ∏ v ∈ U, wpVolume G (D.genus v) (D.boundaryCount v) (D.boundaryLengths x v) /
        (2*Real.pi^2)^(dimension (D.genus v) (D.boundaryCount v)) := by
  calc
    _ = ∏ i : Fin U.card, wpVolume G (D.genus (enumeration D U i).val)
        (D.boundaryCount (enumeration D U i).val) (D.boundaryLengths x (enumeration D U i).val) /
        (2*Real.pi^2)^(dimension (D.genus (enumeration D U i).val)
          (D.boundaryCount (enumeration D U i).val)) := by
      unfold normalizedCarrierVolumeProduct
      apply Finset.prod_congr rfl
      intro i _
      change wpVolume G (D.genus (enumeration D U i).val)
        (cuspCount D (enumeration D U i).val+slotCount D (enumeration D U i).val)
        (extendBoundaryLengths _ (CutBoundary.physicalSlotLengths D _ (sideLab D _) x)) /
          (2*Real.pi^2)^(dimension (D.genus (enumeration D U i).val)
            (cuspCount D (enumeration D U i).val+slotCount D (enumeration D U i).val))=_
      rw [←actual_component_volume D P G _ x hx (hs _),←CarrierCut.boundaryCount_eq]
    _ = _ := prod_dataOn D U (fun q => wpVolume G (D.genus q) (D.boundaryCount q) (D.boundaryLengths x q) /
      (2*Real.pi^2)^(dimension (D.genus q) (D.boundaryCount q)))

lemma full_volume_product_actual (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (U : Finset (Fin D.components)) (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hs : ∀ v, Stable (D.genus v) (D.boundaryCount v)) :
    carrierVolumeProduct P G (genera D U) (cusps D U) (slots D U) (lengths D U x)*
      exteriorVolumeProduct P G (genera D (outsideVertices D U)) (slots D (outsideVertices D U))
        (cusps D (outsideVertices D U)) (lengths D (outsideVertices D U) x)=D.volumeProduct G x := by
  classical
  rw [carrier_product_actual D P G U x hx hs,exterior_product_actual D P G _ x hx hs,mul_comm]
  exact Finset.prod_sdiff (Finset.subset_univ U)

end WP.V5.Stage1.CarrierFamily
