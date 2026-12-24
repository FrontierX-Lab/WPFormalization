import Papers.WP.Proof.Geometry.ActualExteriorArc.Localization
import Mathlib.Topology.Order.Compact

/-! First-entry/last-exit selection is an OWN closed-set argument. It does
not yet assert projection injectivity, essentiality or avoidance of every
other selected core. Those are separate geometric obligations. -/
noncomputable section
set_option autoImplicit false
open Set
namespace WP.V5.Stage1.ExteriorArc

lemma closed_pair_exterior_subsegment {X : Type*} [TopologicalSpace X]
    (A B : Set X) (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (a : ℝ → X) (ha : Continuous a) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hstart : a 0 ∈ A) (hend : a ℓ ∈ B) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ ℓ ∧
      a s ∈ frontier A ∧ a t ∈ frontier B ∧
      (∀ u ∈ Ioo s t, a u ∉ A ∪ B) ∧ t-s ≤ ℓ := by
  let E : Set ℝ := Icc 0 ℓ ∩ a ⁻¹' B
  have hE : IsCompact E := isCompact_Icc.inter_right (hB.preimage ha)
  have hEn : E.Nonempty := ⟨ℓ,⟨⟨hℓ,le_rfl⟩,hend⟩⟩
  obtain ⟨t,ht,hmin⟩ := hE.exists_isLeast hEn
  have ht0 : 0 ≤ t := ht.1.1
  have htℓ : t ≤ ℓ := ht.1.2
  have htB : a t ∈ B := ht.2
  let D : Set ℝ := Icc 0 t ∩ a ⁻¹' A
  have hD : IsCompact D := isCompact_Icc.inter_right (hA.preimage ha)
  have hDn : D.Nonempty := ⟨0,⟨⟨le_rfl,ht0⟩,hstart⟩⟩
  obtain ⟨s,hs,hmax⟩ := hD.exists_isGreatest hDn
  have hs0 : 0 ≤ s := hs.1.1
  have hsA : a s ∈ A := hs.2
  have hst : s < t := lt_of_le_of_ne hs.1.2 (by
    intro he
    exact Set.disjoint_left.mp hAB (he ▸ hsA) htB)
  have havoid : ∀ u ∈ Ioo s t, a u ∉ A ∪ B := by
    intro u hu hab
    rcases hab with h | h
    · have huD : u ∈ D := ⟨⟨hs0.trans hu.1.le,hu.2.le⟩,h⟩
      exact (not_le_of_gt hu.1) (hmax huD)
    · have huE : u ∈ E := ⟨⟨hs0.trans hu.1.le,hu.2.le.trans htℓ⟩,h⟩
      exact (not_le_of_gt hu.2) (hmin huE)
  have hscl : s ∈ closure (Ioo s t) := by
    rw [closure_Ioo hst.ne]
    exact ⟨le_rfl,hst.le⟩
  have htcl : t ∈ closure (Ioo s t) := by
    rw [closure_Ioo hst.ne]
    exact ⟨hst.le,le_rfl⟩
  have hfrontA : a s ∈ frontier A := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure hsA,?_⟩
    apply closure_mono (t:=Aᶜ) (fun x hx => ?_) (mem_closure_image ha.continuousAt hscl)
    obtain ⟨u,hu,rfl⟩ := hx
    exact fun h => havoid u hu (Or.inl h)
  have hfrontB : a t ∈ frontier B := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure htB,?_⟩
    apply closure_mono (t:=Bᶜ) (fun x hx => ?_) (mem_closure_image ha.continuousAt htcl)
    obtain ⟨u,hu,rfl⟩ := hx
    exact fun h => havoid u hu (Or.inr h)
  exact ⟨s,t,hs0,hst,htℓ,hfrontA,hfrontB,havoid,by linarith⟩

end WP.V5.Stage1.ExteriorArc
