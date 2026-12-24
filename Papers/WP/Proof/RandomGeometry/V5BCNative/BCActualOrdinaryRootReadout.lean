import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRootBranching

/-! The actual measurable root readout of the original ordinary angle
tree keeps the retained root patch and every genuine outgoing subtree. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

/-- Tag a retained ordinary root by its original shape and outgoing red
port, when present. The incoming side is always black. -/
abbrev OrdinaryRootTag := Σ s : Shape, Option (LeafNodeIndex s)

instance ordinaryRootTag_measurableSpace : MeasurableSpace OrdinaryRootTag := ⊤

instance ordinaryRootTag_measurableSingleton : MeasurableSingletonClass OrdinaryRootTag :=
  ⟨fun _ => trivial⟩

/-- One observed ordinary root and its original complete black children. -/
abbrev OrdinaryRootForest :=
  Σ p : OrdinaryRootTag, Coordinates p.1 × (OrdinaryRootBlackSlot p.1 p.2 → FiniteTree)

private def ordinaryFallbackRootForest : OrdinaryRootForest :=
  ⟨⟨.nil, none⟩, 0, fun _ => ⟨.nil, 0⟩⟩

/-- The chartwise root extraction keeps the actual split coordinates and
the true original complete black side trees. -/
def ordinaryRootReadoutAt (t : Shape) (a : OrdinaryFiniteGraftIndex t) (x : Coordinates t) :
    OrdinaryRootForest :=
  ⟨⟨a.val.skeleton, a.val.red⟩, Prod.map id (ordinaryGraftBlackForest a.val)
    (splitOrdinaryFiniteGraft t a x)⟩

theorem measurable_ordinaryRootReadoutAt (t : Shape) (a : OrdinaryFiniteGraftIndex t) :
    Measurable (ordinaryRootReadoutAt t a) := by
  have hForest : Measurable (ordinaryGraftBlackForest a.val) :=
    Measurable.of_eval fun j =>
      (WP.V5.BC.measurable_sigma_inclusion (a.val.children j.val)).comp (measurable_pi_apply j.val)
  exact (WP.V5.BC.measurable_sigma_inclusion
    (⟨a.val.skeleton, a.val.red⟩ : OrdinaryRootTag)).comp
    ((measurable_id.prodMap hForest).comp (splitOrdinaryFiniteGraft t a).measurable)

private def ordinaryRootReadoutInShape (t : Shape) (x : Coordinates t) :
    OrdinaryRootForest := by
  classical
  exact if h : ∃ a : OrdinaryFiniteGraftIndex t, x ∈ ordinaryFiniteGraftFibre t a then
    ordinaryRootReadoutAt t h.choose x
  else ordinaryFallbackRootForest

private theorem ordinaryRootReadoutInShape_eq_of_mem (t : Shape) (a : OrdinaryFiniteGraftIndex t)
    (x : Coordinates t) (hx : x ∈ ordinaryFiniteGraftFibre t a) :
    ordinaryRootReadoutInShape t x = ordinaryRootReadoutAt t a x := by
  have h : ∃ a : OrdinaryFiniteGraftIndex t, x ∈ ordinaryFiniteGraftFibre t a := ⟨a, hx⟩
  rw [ordinaryRootReadoutInShape, dite_eq_left h]
  have hUnique : h.choose = a := by
    by_contra hn
    exact (Set.disjoint_left.mp (ordinaryFiniteGraftFibre_disjoint t hn)) h.choose_spec hx
  rw [hUnique]

/-- Read the unique physical root on the original complete ordinary tree. -/
def ordinaryRootReadout (x : FiniteTree) : OrdinaryRootForest :=
  ordinaryRootReadoutInShape x.1 x.2

theorem ordinaryRootReadout_eq_on_fibre (t : Shape) (a : OrdinaryFiniteGraftIndex t)
    (x : Coordinates t) (hx : x ∈ ordinaryFiniteGraftFibre t a) :
    ordinaryRootReadout ⟨t, x⟩ = ordinaryRootReadoutAt t a x :=
  ordinaryRootReadoutInShape_eq_of_mem t a x hx

private theorem measurable_ordinaryRootReadoutInShape (t : Shape) :
    Measurable (ordinaryRootReadoutInShape t) := by
  classical
  intro E hE
  let S := ⋃ a : OrdinaryFiniteGraftIndex t, ordinaryFiniteGraftFibre t a
  let X := ⋃ a : OrdinaryFiniteGraftIndex t,
    (ordinaryFiniteGraftFibre t a) ∩ (ordinaryRootReadoutAt t a ⁻¹' E)
  let Y := if ordinaryFallbackRootForest ∈ E then Sᶜ else ∅
  have hS : MeasurableSet S := MeasurableSet.iUnion fun a =>
    measurableSet_ordinaryFiniteGraftFibre t a
  have hX : MeasurableSet X := MeasurableSet.iUnion fun a =>
    (measurableSet_ordinaryFiniteGraftFibre t a).inter (measurable_ordinaryRootReadoutAt t a hE)
  have hY : MeasurableSet Y := by
    by_cases h : ordinaryFallbackRootForest ∈ E
    · simpa only [Y, ite_eq_left h] using hS.compl
    · simpa only [Y, ite_eq_right h] using
        (MeasurableSet.empty : MeasurableSet (∅ : Set (Coordinates t)))
  have hEq : ordinaryRootReadoutInShape t ⁻¹' E = X ∪ Y := by
    ext x
    by_cases h : ∃ a : OrdinaryFiniteGraftIndex t, x ∈ ordinaryFiniteGraftFibre t a
    · obtain ⟨a, ha⟩ := h
      have hNotY : x ∉ Y := by
        change x ∉ (if ordinaryFallbackRootForest ∈ E then Sᶜ else ∅)
        by_cases hOld : ordinaryFallbackRootForest ∈ E
        · rw [ite_eq_left hOld, mem_compl_iff, not_not]
          exact mem_iUnion.mpr ⟨a, ha⟩
        · rw [ite_eq_right hOld]
          exact notMem_empty x
      rw [mem_preimage, mem_union, or_iff_left hNotY,
        ordinaryRootReadoutInShape_eq_of_mem t a x ha]
      constructor
      · intro hx
        exact mem_iUnion.mpr ⟨a, ha, hx⟩
      · intro hx
        obtain ⟨b, hb, hRead⟩ := mem_iUnion.mp hx
        change ordinaryRootReadoutAt t b x ∈ E at hRead
        rw [← ordinaryRootReadoutInShape_eq_of_mem t a x ha,
          ordinaryRootReadoutInShape_eq_of_mem t b x hb]
        exact hRead
    · have hNotX : x ∉ X := fun hx =>
        let ⟨a, ha, _⟩ := mem_iUnion.mp hx
        h ⟨a, ha⟩
      have hComp : x ∈ Sᶜ := fun hx => h (mem_iUnion.mp hx)
      rw [mem_preimage, mem_union, or_iff_right hNotX, ordinaryRootReadoutInShape, dite_eq_right h]
      by_cases hOld : ordinaryFallbackRootForest ∈ E
      · exact iff_of_true hOld (by simpa only [Y, ite_eq_left hOld] using hComp)
      · simp only [Y, ite_eq_right hOld, hOld, notMem_empty]
  rw [hEq]
  exact hX.union hY

theorem measurable_ordinaryRootReadout : Measurable ordinaryRootReadout :=
  WP.V5.BC.measurable_sigma_sections _ measurable_ordinaryRootReadoutInShape

end WP.V5.Brownian.BC.OrdinaryOffspring
