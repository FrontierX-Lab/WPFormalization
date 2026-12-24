import Papers.WP.Proof.Local.AxisIntersection.Chains
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.Matrix

noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.AxisIntersection
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier

/-- The actual positive-axis/hyperbolic locus is open in effective PSL₂.
Only a single element is lifted for the trace test; there is no group-spin
or positive peripheral-trace assumption. -/
theorem isOpen_isAxial : IsOpen {g : PSL2 | IsAxial g} := by
  let U : Set SL(2,ℝ) := {A | 2 < |Matrix.trace A.val|}
  have hU : IsOpen U := isOpen_lt continuous_const
    ((Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous).matrix_trace.abs)
  have he : ((↑) : SL(2,ℝ) → PSL2) '' U = {g : PSL2 | IsAxial g} := by
    ext g
    constructor
    · rintro ⟨A,hA,rfl⟩
      exact (isAxial_mk_iff A).mpr hA
    · intro hg
      obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective g
      exact ⟨A,(isAxial_mk_iff A).mp hg,rfl⟩
  rw [←he]
  exact QuotientGroup.isOpenMap_coe U hU

theorem measurableSet_isAxial : MeasurableSet {g : PSL2 | IsAxial g} :=
  isOpen_isAxial.measurableSet

/-- Actual hyperbolic axes intersect, with the positive-axis filters kept
explicit. In particular the identity's whole-plane minimum locus cannot
create a false geometric edge. -/
theorem measurableSet_positiveAxisIntersection {S : Type*} [MeasurableSpace S]
    (a b : S → PSL2) (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {s | IsAxial (a s) ∧ IsAxial (b s) ∧
      (axisSet (a s) ∩ axisSet (b s)).Nonempty} :=
  (measurableSet_isAxial.preimage ha).inter
    ((measurableSet_isAxial.preimage hb).inter
      (measurableSet_axisIntersection_of_measurable a b ha hb))

theorem measurableSet_positiveAxisChain {S I : Type*} [MeasurableSpace S] [Countable I]
    (a : I → S → PSL2) (ha : ∀ i, Measurable (a i)) (i j : I) :
    MeasurableSet {s | Relation.ReflTransGen
      (fun u v : I => IsAxial (a u s) ∧ IsAxial (a v s) ∧
        (axisSet (a u s) ∩ axisSet (a v s)).Nonempty) i j} :=
  measurableSet_reflTransGen _
    (fun u v => measurableSet_positiveAxisIntersection (a u) (a v) (ha u) (ha v)) i j

theorem measurableSet_all_positiveAxisChains {S I J : Type*} [MeasurableSpace S]
    [Countable I] [Countable J] (a : I → S → PSL2) (ha : ∀ i, Measurable (a i))
    (i : I) (target : J → I) :
    MeasurableSet {s | ∀ g : J, Relation.ReflTransGen
      (fun u v : I => IsAxial (a u s) ∧ IsAxial (a v s) ∧
        (axisSet (a u s) ∩ axisSet (a v s)).Nonempty) i (target g)} := by
  have he : {s | ∀ g : J, Relation.ReflTransGen
      (fun u v : I => IsAxial (a u s) ∧ IsAxial (a v s) ∧
        (axisSet (a u s) ∩ axisSet (a v s)).Nonempty) i (target g)} =
      ⋂ g : J, {s | Relation.ReflTransGen
        (fun u v : I => IsAxial (a u s) ∧ IsAxial (a v s) ∧
          (axisSet (a u s) ∩ axisSet (a v s)).Nonempty) i (target g)} := by
    ext s
    simp only [mem_ofPred_eq,mem_iInter]
  rw [he]
  exact MeasurableSet.iInter fun g => measurableSet_positiveAxisChain a ha i (target g)

end WP.V5.Local.AxisIntersection
