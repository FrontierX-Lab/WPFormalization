import Papers.WP.Proof.AlgebraicGeometry.ActualAffinePrimeSpecializationReduced
import Papers.WP.Proof.AlgebraicGeometry.ActualJointInjectionFromPrimeQuotients
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSectionProjSurjective
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarModelImageFieldFibres
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! Faithfulness of a section ideal over a possibly nonreduced base.
We test multiplication after specialization by each base prime and then
use flatness and a prime filtration. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

section Ring

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

private theorem tensor_one_zero_iff (p : Ideal R) (x : A) :
    (1 : R ⧸ p) ⊗ₜ[R] x = 0 ↔ x ∈ p.map (algebraMap R A) := by
  rw [← (quotTensorEquivQuotSMul A p).injective.eq_iff,
    quotTensorEquivQuotSMul_mk_one_tmul, map_zero, Submodule.Quotient.mk_eq_zero,
    Ideal.smul_top_eq_map]
  rfl

set_option maxHeartbeats 1250000 in
-- Compare the module prime filtration with the support on each reduced prime specialization.
/-- The multiplications by the elements of the ideal are jointly injective
if the complement of the ideal is dense in every fibre. -/
theorem actualAffineIdeal_noAnnihilator [IsNoetherianRing R] [Module.Flat R A] (I : Ideal A)
    (hred : ∀ p : PrimeSpectrum R, _root_.IsReduced (A ⧸ p.asIdeal.map (algebraMap R A)))
    (hoff : ∀ (x : A) (P : PrimeSpectrum A), x ∉ P.asIdeal →
      ∃ Q : PrimeSpectrum A, x ∉ Q.asIdeal ∧
        Ideal.comap (algebraMap R A) Q.asIdeal = Ideal.comap (algebraMap R A) P.asIdeal ∧
        ∃ a : I, a.val ∉ Q.asIdeal)
    (x : A) (hx : ∀ a : I, x * a.val = 0) : x = 0 := by
  let d (a : I) := (LinearMap.mulRight A a.val).restrictScalars R
  apply actualJointInjection_of_primeQuotients d
  · intro p z hz
    obtain ⟨b,hb⟩ := TensorProduct.mk_surjective R A (R ⧸ p.asIdeal)
      Ideal.Quotient.mk_surjective z
    change (1 : R ⧸ p.asIdeal) ⊗ₜ[R] b = z at hb
    subst z
    apply (tensor_one_zero_iff p.asIdeal b).mpr
    have hrad := (Ideal.isRadical_iff_quotient_reduced _).mpr (hred p)
    rw [← hrad.radical, Ideal.radical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    intro P hP
    by_contra h
    obtain ⟨Q,hbQ,hQ,a,ha⟩ := hoff b ⟨P,hP.2⟩ h
    have hle : p.asIdeal.map (algebraMap R A) ≤ Q.asIdeal :=
      Ideal.map_le_iff_le_comap.mpr (hQ.symm ▸ Ideal.map_le_iff_le_comap.mp hP.1)
    have hba : b * a.val ∈ p.asIdeal.map (algebraMap R A) :=
      (tensor_one_zero_iff p.asIdeal (b * a.val)).mp (hz a)
    exact (Q.isPrime.mem_or_mem (hle hba)).elim hbQ ha
  · intro a
    rw [map_zero]
    exact hx a

end Ring

variable {Y S : Scheme.{0}} (q : Y ⟶ S) [GeometricallyConnected q]
    (σ : S ⟶ Y) [IsClosedImmersion σ] (hσ : σ ≫ q = 𝟙 _)

include hσ in
/-- Even inside the fibre of a prescribed point the section misses a point
of every open neighbourhood. -/
theorem actualCurveSection_fibre_off (hdim : ∀ y, topologicalKrullDim ↥(q.fiber y) = 1)
    (W : Y.Opens) {y : Y} (hy : y ∈ W) :
    ∃ z : Y, z ∈ W ∧ q z = q y ∧ z ∉ Set.range σ := by
  let s := q.asFiber y
  let g := q.fiberι (q y)
  have hs : g s = y := q.fiberι_asFiber y
  have hg (t : q.fiber (q y)) : q (g t) = q y := by
    have h : g t ∈ q ⁻¹' {q y} := q.range_fiberι (q y) ▸ Set.mem_range_self t
    exact h
  by_contra! h
  have hSub : g ⁻¹' (W : Set Y) ⊆ g ⁻¹' Set.range σ := fun z hz ↦ h (g z) hz (hg z)
  have hsW : g s ∈ W := hs.symm ▸ hy
  have he : g ⁻¹' Set.range σ = ({s} : Set (q.fiber (q y))) := by
    have hpt (z : q.fiber (q y)) (hz : g z ∈ Set.range σ) : g z = σ (q y) := by
      obtain ⟨v,hv⟩ := hz
      have hv' : v = q y := by
        have ht : q (σ v) = v := by rw [← Scheme.Hom.comp_apply, hσ]; rfl
        rw [← ht, hv, hg]
      exact hv.symm.trans (congrArg σ hv')
    ext z
    exact ⟨fun hz ↦ g.isEmbedding.injective
      ((hpt z hz).trans (hpt s (hSub hsW)).symm),
      fun hz ↦ (show z = s from hz).symm ▸ hSub hsW⟩
  have hW : g ⁻¹' (W : Set Y) = g ⁻¹' Set.range σ := by
    refine Set.Subset.antisymm hSub ?_
    rw [he]
    exact Set.singleton_subset_iff.mpr hsW
  have hc : IsClopen (g ⁻¹' Set.range σ) :=
    ⟨σ.isClosedEmbedding.isClosed_range.preimage g.continuous, hW ▸ W.isOpen.preimage g.continuous⟩
  rw [he] at hc
  have hu := hc.eq_univ (Set.singleton_nonempty s)
  let _ : Subsingleton (q.fiber (q y)) := ⟨fun a b => by
    have ha : a ∈ ({s} : Set (q.fiber (q y))) := hu.symm ▸ Set.mem_univ a
    have hb : b ∈ ({s} : Set (q.fiber (q y))) := hu.symm ▸ Set.mem_univ b
    exact ha.trans hb.symm⟩
  have hZero := topologicalKrullDim_zero_of_discreteTopology ↥(q.fiber (q y))
  rw [hdim] at hZero
  exact (by decide : ¬((1 : WithBot ℕ∞) ≤ 0)) hZero

end WP.AlgebraicGeometry.MarkedCurves
