import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas

/-! OWN two-sided collar gluing. This is pure topology of actual maps,
not a supporting-piece, filling or end-classification source assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace WP.V5.Stage1.SupportFilling
open Set Topology

variable {Y : Type u} [TopologicalSpace Y] {X : Type v} [TopologicalSpace X]

def positiveRay (z : Y × Ici (0 : ℝ)) : Y × ℝ := (z.1, z.2.val)
def negativeRay (z : Y × Ici (0 : ℝ)) : Y × ℝ := (z.1, -z.2.val)

def nonnegativePart (t : ℝ) : Ici (0 : ℝ) := ⟨max t 0, le_max_right t 0⟩

def gluedCollarMap (p m : C(Y × Ici (0 : ℝ), X)) (z : Y × ℝ) : X :=
  if 0 ≤ z.2 then p (z.1, nonnegativePart z.2)
  else m (z.1, nonnegativePart (-z.2))

theorem gluedCollarMap_continuous (p m : C(Y × Ici (0 : ℝ), X))
    (hzero : ∀ y, p (y, ⟨0, by simp⟩) = m (y, ⟨0, by simp⟩)) :
    Continuous (gluedCollarMap p m) := by
  unfold gluedCollarMap nonnegativePart
  apply Continuous.if_le
    (p.continuous.comp (by fun_prop))
    (m.continuous.comp (by fun_prop)) continuous_const continuous_snd
  intro z hz
  have ht : z.2 = 0 := hz.symm
  simpa only [Function.comp_apply, ht, neg_zero, max_self] using hzero z.1

theorem gluedCollarMap_positive (p m : C(Y × Ici (0 : ℝ), X))
    (z : Y × Ici (0 : ℝ)) : gluedCollarMap p m (positiveRay z) = p z := by
  have hz : (0 : ℝ) ≤ z.2.val := z.2.property
  simp only [gluedCollarMap, nonnegativePart, positiveRay, hz, ite_true, max_eq_left hz]

theorem gluedCollarMap_negative (p m : C(Y × Ici (0 : ℝ), X))
    (hzero : ∀ y, p (y, ⟨0, by simp⟩) = m (y, ⟨0, by simp⟩))
    (z : Y × Ici (0 : ℝ)) : gluedCollarMap p m (negativeRay z) = m z := by
  by_cases hz : z.2.val = 0
  · have hzz : z.2 = (⟨0, by simp⟩ : Ici (0 : ℝ)) := Subtype.ext hz
    have hr : negativeRay z = positiveRay z := by
      apply Prod.ext
      · rfl
      · dsimp only [negativeRay, positiveRay]
        linarith
    rw [hr, gluedCollarMap_positive]
    simpa only [← hzz, Prod.mk.eta] using hzero z.1
  · have ht : 0 < z.2.val := lt_of_le_of_ne z.2.property (Ne.symm hz)
    have hn : ¬0 ≤ -z.2.val := by linarith
    have hp : (0 : ℝ) ≤ z.2.val := z.2.property
    simp only [gluedCollarMap, nonnegativePart, negativeRay, hn, ite_false, neg_neg, max_eq_left hp]

/-- Closed images on the two actual rays remain closed after gluing. -/
theorem gluedCollarMap_isClosedMap (p m : C(Y × Ici (0 : ℝ), X))
    (hp : IsClosedMap p) (hm : IsClosedMap m)
    (hzero : ∀ y, p (y, ⟨0, by simp⟩) = m (y, ⟨0, by simp⟩)) :
    IsClosedMap (gluedCollarMap p m) := by
  intro K hK
  have hEq : gluedCollarMap p m '' K =
      p '' (positiveRay ⁻¹' K) ∪ m '' (negativeRay ⁻¹' K) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases ht : 0 ≤ z.2
      · left
        refine ⟨(z.1, ⟨z.2, ht⟩), hz, ?_⟩
        simpa only [positiveRay, Prod.mk.eta] using
          (gluedCollarMap_positive p m (z.1, ⟨z.2, ht⟩)).symm
      · right
        have ht' : 0 ≤ -z.2 := le_of_lt (neg_pos.mpr (lt_of_not_ge ht))
        refine ⟨(z.1, ⟨-z.2, ht'⟩), ?_, ?_⟩
        · simpa only [Set.mem_preimage, negativeRay, neg_neg, Prod.mk.eta] using hz
        · simpa only [negativeRay, neg_neg, Prod.mk.eta] using
            (gluedCollarMap_negative p m hzero (z.1, ⟨-z.2, ht'⟩)).symm
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨positiveRay z, hz, gluedCollarMap_positive p m z⟩
      · exact ⟨negativeRay z, hz, gluedCollarMap_negative p m hzero z⟩
  rw [hEq]
  exact (hp _ (hK.preimage (by change Continuous (fun z : Y × Ici (0 : ℝ) => (z.1, z.2.val)); fun_prop))).union
    (hm _ (hK.preimage (by change Continuous (fun z : Y × Ici (0 : ℝ) => (z.1, -z.2.val)); fun_prop)))

/-- Genuine two-sided attachment: the actual maps can intersect ONLY at
matching zero endpoints. No complement or filling conclusion is assumed. -/
theorem gluedCollarMap_injective (p m : C(Y × Ici (0 : ℝ), X))
    (hp : Function.Injective p) (hm : Function.Injective m)
    (hcross : ∀ a b, p a = m b → a.1 = b.1 ∧ a.2.val = 0 ∧ b.2.val = 0) :
    Function.Injective (gluedCollarMap p m) := by
  intro x y h
  by_cases hx : 0 ≤ x.2 <;> by_cases hy : 0 ≤ y.2
  · simp only [gluedCollarMap, nonnegativePart, hx, hy, ite_true] at h
    have he := hp h
    apply Prod.ext
    · exact congrArg (fun z : Y × Ici (0 : ℝ) => z.1) he
    · simpa only [max_eq_left hx, max_eq_left hy] using
        congrArg (fun z : Y × Ici (0 : ℝ) => z.2.val) he
  · simp only [gluedCollarMap, nonnegativePart, hx, hy, ite_true, ite_false] at h
    have hy' : 0 ≤ -y.2 := le_of_lt (neg_pos.mpr (lt_of_not_ge hy))
    obtain ⟨hxy, hx0, hy0⟩ := hcross _ _ h
    apply Prod.ext
    · exact hxy
    · have hx0' : x.2 = 0 := by simpa only [max_eq_left hx] using hx0
      have hy0' : -y.2 = 0 := by simpa only [max_eq_left hy'] using hy0
      linarith
  · simp only [gluedCollarMap, nonnegativePart, hx, hy, ite_true, ite_false] at h
    have hx' : 0 ≤ -x.2 := le_of_lt (neg_pos.mpr (lt_of_not_ge hx))
    obtain ⟨hyx, hy0, hx0⟩ := hcross _ _ h.symm
    apply Prod.ext
    · exact hyx.symm
    · have hx0' : -x.2 = 0 := by simpa only [max_eq_left hx'] using hx0
      have hy0' : y.2 = 0 := by simpa only [max_eq_left hy] using hy0
      linarith
  · simp only [gluedCollarMap, nonnegativePart, hx, hy, ite_false] at h
    have hx' : 0 ≤ -x.2 := le_of_lt (neg_pos.mpr (lt_of_not_ge hx))
    have hy' : 0 ≤ -y.2 := le_of_lt (neg_pos.mpr (lt_of_not_ge hy))
    have he := hm h
    apply Prod.ext
    · exact congrArg (fun z : Y × Ici (0 : ℝ) => z.1) he
    · have ht : -x.2 = -y.2 := by
        simpa only [max_eq_left hx', max_eq_left hy'] using
          congrArg (fun z : Y × Ici (0 : ℝ) => z.2.val) he
      exact neg_injective ht

theorem gluedCollarMap_range (p m : C(Y × Ici (0 : ℝ), X))
    (hzero : ∀ y, p (y, ⟨0, by simp⟩) = m (y, ⟨0, by simp⟩)) :
    range (gluedCollarMap p m) = range p ∪ range m := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    unfold gluedCollarMap
    split_ifs
    · exact Or.inl (mem_range_self _)
    · exact Or.inr (mem_range_self _)
  · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact ⟨positiveRay z, gluedCollarMap_positive p m z⟩
    · exact ⟨negativeRay z, gluedCollarMap_negative p m hzero z⟩

/-- Two closed embedded actual half-collars glued at their matching physical
circles give a homeomorphism to their WHOLE actual union. -/
def gluedCollarHomeomorph (p m : C(Y × Ici (0 : ℝ), X))
    (hp : IsClosedEmbedding p) (hm : IsClosedEmbedding m)
    (hzero : ∀ y, p (y, ⟨0, by simp⟩) = m (y, ⟨0, by simp⟩))
    (hcross : ∀ a b, p a = m b → a.1 = b.1 ∧ a.2.val = 0 ∧ b.2.val = 0) :
    (Y × ℝ) ≃ₜ (range p ∪ range m : Set X) :=
  (IsClosedEmbedding.of_continuous_injective_isClosedMap
    (gluedCollarMap_continuous p m hzero)
    (gluedCollarMap_injective p m hp.injective hm.injective hcross)
    (gluedCollarMap_isClosedMap p m hp.isClosedMap hm.isClosedMap hzero)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (gluedCollarMap_range p m hzero))

end WP.V5.Stage1.SupportFilling
