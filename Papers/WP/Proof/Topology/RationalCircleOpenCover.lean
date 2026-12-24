import Papers.WP.Proof.Topology.RationalSingularMayerVietoris
import Papers.WP.Proof.Geometry.CyclicArcCircle
import Papers.WP.Proof.Geometry.JordanClosedSquareModel
import Mathlib.Topology.Instances.AddCircle.Real

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric CategoryTheory
open WP.Topology

namespace WP.Topology.RationalCircle

abbrev circle := AddCircle (1 : ℝ)
local instance instFactLtRealOfNat_wPFormalization : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def puncture (a : ℝ) : Set circle := {(a : circle)}ᶜ

def punctureChart (a : ℝ) : Ioo a (a + 1) ≃ₜ puncture a :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).toHomeomorphSourceTarget

@[simp] lemma punctureChart_apply (a : ℝ) (t : Ioo a (a + 1)) :
    ((punctureChart a t).val : circle) = (t.val : circle) := rfl

lemma punctureChart_symm_coe (a : ℝ) (z : puncture a) :
    (((punctureChart a).symm z).val : circle) = z.val :=
  congrArg Subtype.val ((punctureChart a).apply_symm_apply z)

lemma coe_eq_iff {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t ∈ Ico 0 1) :
    (s : circle) = (t : circle) ↔ s = t :=
  AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (by simpa only [zero_add] using Ioo_subset_Ico_self hs)
    (by simpa only [zero_add] using ht)

lemma zero_ne_half : (0 : circle) ≠ ((1 / 2 : ℝ) : circle) := by
  intro h
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (x := (0 : ℝ)) (y := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mp h
  norm_num at he

abbrev first : Set circle := puncture 0
abbrev second : Set circle := puncture (1 / 2)
abbrev overlap := (first ∩ second : Set circle)

lemma puncture_isOpen (a : ℝ) : IsOpen (puncture a) := isOpen_compl_singleton

lemma cover (x : circle) : x ∈ interior first ∨ x ∈ interior second := by
  rw [(puncture_isOpen 0).interior_eq, (puncture_isOpen (1 / 2)).interior_eq]
  by_cases hx : x = 0
  · subst x; exact Or.inr zero_ne_half
  · exact Or.inl hx

theorem firstContractible : ContractibleSpace first := by
  let : ContractibleSpace (Ioo (0 : ℝ) (0 + 1)) :=
    (convex_Ioo (𝕜 := ℝ) (0 : ℝ) (0 + 1)).contractibleSpace ⟨1 / 2, by norm_num⟩
  exact (punctureChart 0).contractibleSpace_iff.mp inferInstance

theorem secondContractible : ContractibleSpace second := by
  let : ContractibleSpace (Ioo (1 / 2 : ℝ) (1 / 2 + 1)) :=
    (convex_Ioo (𝕜 := ℝ) (1 / 2 : ℝ) (1 / 2 + 1)).contractibleSpace ⟨1, by norm_num⟩
  exact (punctureChart (1 / 2)).contractibleSpace_iff.mp inferInstance

def overlapCoordinate (w : overlap) : ℝ :=
  ((punctureChart 0).symm ⟨w.val, w.property.1⟩).val

lemma overlapCoordinate_mem (w : overlap) : overlapCoordinate w ∈ Ioo 0 1 := by
  simpa only [zero_add, overlapCoordinate] using
    ((punctureChart 0).symm ⟨w.val, w.property.1⟩).property

lemma overlapCoordinate_coe (w : overlap) : (overlapCoordinate w : circle) = w.val :=
  punctureChart_symm_coe 0 ⟨w.val, w.property.1⟩

lemma overlapCoordinate_ne_half (w : overlap) : overlapCoordinate w ≠ (1 / 2 : ℝ) := by
  intro h
  apply w.property.2
  change w.val = ((1 / 2 : ℝ) : circle)
  rw [← overlapCoordinate_coe w, h]

lemma continuous_overlapCoordinate : Continuous overlapCoordinate := by
  unfold overlapCoordinate
  fun_prop

abbrev overlapParameter := {t : ℝ // t ∈ Ioo 0 1 ∧ t ≠ (1 / 2 : ℝ)}

def overlapChart : overlap ≃ₜ overlapParameter where
  toFun w := ⟨overlapCoordinate w, overlapCoordinate_mem w, overlapCoordinate_ne_half w⟩
  invFun t := ⟨(t.val : circle), by
    constructor
    · intro he
      have hh := (coe_eq_iff t.property.1 (show (0 : ℝ) ∈ Ico 0 1 by norm_num)).mp he
      linarith [t.property.1.1]
    · intro he
      exact t.property.2 ((coe_eq_iff t.property.1 (by norm_num)).mp he)⟩
  left_inv w := Subtype.ext (overlapCoordinate_coe w)
  right_inv t := by
    apply Subtype.ext
    change ((punctureChart 0).symm ((punctureChart 0)
      ⟨t.val, by simpa only [zero_add] using t.property.1⟩)).val = t.val
    rw [(punctureChart 0).symm_apply_apply]
  continuous_toFun := continuous_overlapCoordinate.subtype_mk _
  continuous_invFun := by fun_prop

def lowerComponent : Set overlap := {w | overlapCoordinate w < 1 / 2}
def upperComponent : Set overlap := {w | 1 / 2 < overlapCoordinate w}

lemma lowerComponent_isOpen : IsOpen lowerComponent :=
  isOpen_Iio.preimage continuous_overlapCoordinate
lemma upperComponent_isOpen : IsOpen upperComponent :=
  isOpen_Ioi.preimage continuous_overlapCoordinate

lemma components_cover (w : overlap) :
    w ∈ interior lowerComponent ∨ w ∈ interior upperComponent := by
  rw [lowerComponent_isOpen.interior_eq, upperComponent_isOpen.interior_eq]
  exact (overlapCoordinate_ne_half w).lt_or_gt

lemma components_disjoint : Disjoint lowerComponent upperComponent := by
  apply disjoint_left.mpr
  intro w hw hv
  change overlapCoordinate w < 1 / 2 at hw
  change 1 / 2 < overlapCoordinate w at hv
  exact (not_lt_of_ge hw.le) hv

private def lowerParameterChart :
    {t : overlapParameter // t.val < (1 / 2 : ℝ)} ≃ₜ Ioo (0 : ℝ) (1 / 2) where
  toFun t := ⟨t.val.val, t.val.property.1.1, t.property⟩
  invFun t := ⟨⟨t.val, ⟨t.property.1, by linarith [t.property.2]⟩,
    ne_of_lt t.property.2⟩, t.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def upperParameterChart :
    {t : overlapParameter // (1 / 2 : ℝ) < t.val} ≃ₜ Ioo (1 / 2 : ℝ) 1 where
  toFun t := ⟨t.val.val, t.property, t.val.property.1.2⟩
  invFun t := ⟨⟨t.val, ⟨by linarith [t.property.1], t.property.2⟩,
    ne_of_gt t.property.1⟩, t.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def lowerComponentChart : lowerComponent ≃ₜ Ioo (0 : ℝ) (1 / 2) :=
  (overlapChart.subtype (fun _ => Iff.rfl)).trans lowerParameterChart

def upperComponentChart : upperComponent ≃ₜ Ioo (1 / 2 : ℝ) 1 :=
  (overlapChart.subtype (fun _ => Iff.rfl)).trans upperParameterChart

theorem lowerContractible : ContractibleSpace lowerComponent := by
  let : ContractibleSpace (Ioo (0 : ℝ) (1 / 2)) :=
    (convex_Ioo (𝕜 := ℝ) (0 : ℝ) (1 / 2)).contractibleSpace ⟨1 / 4, by norm_num⟩
  exact lowerComponentChart.contractibleSpace_iff.mpr inferInstance

theorem upperContractible : ContractibleSpace upperComponent := by
  let : ContractibleSpace (Ioo (1 / 2 : ℝ) 1) :=
    (convex_Ioo (𝕜 := ℝ) (1 / 2 : ℝ) 1).contractibleSpace ⟨3 / 4, by norm_num⟩
  exact upperComponentChart.contractibleSpace_iff.mpr inferInstance


def lowerPoint : lowerComponent := lowerComponentChart.symm ⟨1 / 4, by norm_num⟩
def upperPoint : upperComponent := upperComponentChart.symm ⟨3 / 4, by norm_num⟩

@[simp] lemma lowerPoint_coe : lowerPoint.val.val = ((1 / 4 : ℝ) : circle) := rfl
@[simp] lemma upperPoint_coe : upperPoint.val.val = ((3 / 4 : ℝ) : circle) := rfl

private def squareLoop : ℝ → Schoenflies.Plane :=
  Schoenflies.isJordanCurve_modelCurve.choose
private lemma squareLoop_isLoop : Schoenflies.IsLoop squareLoop :=
  Schoenflies.isJordanCurve_modelCurve.choose_spec.1
private lemma squareLoop_image : squareLoop '' unitInterval = Schoenflies.modelCurve :=
  Schoenflies.isJordanCurve_modelCurve.choose_spec.2

private def squareArcs (_ : Fin 1) (t : unitInterval) : Schoenflies.Plane := squareLoop t

private lemma squareArcs_continuous (a : Fin 1) : Continuous (squareArcs a) :=
  continuousOn_iff_continuous_domRestrict.mp squareLoop_isLoop.continuousOn

private lemma squareArcs_join (a : Fin 1) :
    squareArcs a 1 = squareArcs ((1 : Equiv.Perm (Fin 1)) a) 0 :=
  squareLoop_isLoop.closes.symm

private lemma squareArcs_fibers (a b : Fin 1 × unitInterval)
    (he : squareArcs a.1 a.2 = squareArcs b.1 b.2) :
    CyclicArcCircle.CyclicFiber (1 : Equiv.Perm (Fin 1)) a b := by
  rcases squareLoop_isLoop.param_eq_or a.2.property b.2.property he with h | h | h
  · exact Or.inl (Prod.ext (Subsingleton.elim _ _) (Subtype.ext h))
  · exact Or.inr (Or.inr ⟨Subtype.ext h.1, Subtype.ext h.2, Subsingleton.elim _ _⟩)
  · exact Or.inr (Or.inl ⟨Subtype.ext h.1, Subtype.ext h.2, Subsingleton.elim _ _⟩)

private lemma squareArcs_union : CyclicArcCircle.arcUnion squareArcs = Schoenflies.modelCurve := by
  ext x
  rw [← squareLoop_image]
  constructor
  · intro hx
    obtain ⟨a, t, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨t.val, t.property, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact Set.mem_iUnion.mpr ⟨0, ⟨⟨t, ht⟩, rfl⟩⟩

/-- The existing genuine square loop descends through the actual one-arc cyclic quotient. -/
def circleSquareHomeomorph : circle ≃ₜ Schoenflies.modelCurve :=
  (CyclicArcCircle.circleArcHomeomorph (1 : Equiv.Perm (Fin 1))
    (Equiv.Perm.isCycleOn_one.mpr (by intro a _ b _; exact Subsingleton.elim a b)) 0 squareArcs
      squareArcs_continuous squareArcs_join squareArcs_fibers).trans
    (Homeomorph.setCongr squareArcs_union)

def squareSphereHomeomorph : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ Schoenflies.modelCurve :=
  (ClosedSquareModel.planeCoordinates.image (sphere (0 : Fin 2 → ℝ) 1)).trans
    (Homeomorph.setCongr ClosedSquareModel.planeCoordinates_image_sphere)

/-- Genuine max-norm boundary; no canonical positive orientation is asserted. -/
def circleBoundaryHomeomorph : circle ≃ₜ sphere (0 : Fin 2 → ℝ) 1 :=
  circleSquareHomeomorph.trans squareSphereHomeomorph.symm

end WP.Topology.RationalCircle
