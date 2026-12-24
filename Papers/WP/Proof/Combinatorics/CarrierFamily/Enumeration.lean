import Papers.WP.Proof.Combinatorics.CarrierCut.Outside
import Papers.WP.Proof.Combinatorics.V5GraphLabels.LabelCardinality
import Papers.WP.Proof.Combinatorics.CutBoundary.Volume

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.CarrierFamily
open WP.External WP.V5.Stage1.CarrierCut
open scoped BigOperators
variable {n r : ℕ} (D : MulticurveCutData n r)

def enumeration (U : Finset (Fin D.components)) : Fin U.card ≃ {v // v ∈ U} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm

def dataOn {M : Type*} (U : Finset (Fin D.components)) (f : Fin D.components → M) : Fin U.card → M :=
  fun i => f (enumeration D U i).val

lemma sum_dataOn {M : Type*} [AddCommMonoid M] (U : Finset (Fin D.components))
    (f : Fin D.components → M) : (∑ i, dataOn D U f i)=∑ v ∈ U, f v := by
  calc
    _ = ∑ v : {v // v ∈ U}, f v.val := Equiv.sum_comp (enumeration D U) (fun v => f v.val)
    _ = _ := by simp only [Finset.sum_coe_sort]

lemma prod_dataOn {M : Type*} [CommMonoid M] (U : Finset (Fin D.components))
    (f : Fin D.components → M) : (∏ i, dataOn D U f i)=∏ v ∈ U, f v := by
  calc
    _ = ∏ v : {v // v ∈ U}, f v.val := Equiv.prod_comp (enumeration D U) (fun v => f v.val)
    _ = _ := by simp only [Finset.prod_coe_sort]

def genera (U : Finset (Fin D.components)) : Fin U.card → ℕ := dataOn D U D.genus
def cusps (U : Finset (Fin D.components)) : Fin U.card → ℕ := dataOn D U (cuspCount D)
def slots (U : Finset (Fin D.components)) : Fin U.card → ℕ := dataOn D U (slotCount D)

/-- A complete enumeration of all actual sides at an actual component. -/
def sideLab (v : Fin D.components) : Fin (slotCount D v) ≃ WP.V5.Local.CutSlot.CarrierSide D v :=
  (Fintype.equivFinOfCardEq (by simp only [slotCount,Fintype.card_subtype])).symm

def lengths (U : Finset (Fin D.components)) (x : Fin r → ℝ) : ∀ i, Fin (slots D U i) → ℝ :=
  fun i => WP.V5.Stage1.CutBoundary.physicalSlotLengths D (enumeration D U i).val
    (sideLab D (enumeration D U i).val) x

end WP.V5.Stage1.CarrierFamily
