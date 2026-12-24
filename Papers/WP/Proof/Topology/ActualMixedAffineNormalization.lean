import Papers.WP.Proof.Geometry.ActualFiniteCutCellularEuler
import Papers.WP.Proof.Geometry.ActualCoreStandardPair
import Mathlib.GroupTheory.Perm.ViaEmbedding

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric unitInterval _root_.Topology
open scoped UpperHalfPlane Topology

namespace WP.Topology.ActualMixedNormalization

/-- Endpoint-preserving corrections normalize genuine inverse interval transports.
The map on the larger member is the TRUE mate transport after reversal. -/
theorem exists_pair_parameters {n : ℕ} (m : Equiv.Perm (Fin n))
    (hm : Function.Involutive m) (ψ : Fin n → I ≃ₜ I)
    (h0 : ∀ i, m i ≠ i → ψ i 0 = 1) (h1 : ∀ i, m i ≠ i → ψ i 1 = 0)
    (hinv : ∀ i, m i ≠ i → ψ (m i) = (ψ i).symm) :
    ∃ η : Fin n → I ≃ₜ I,
      (∀ i, η i 0 = 0) ∧ (∀ i, η i 1 = 1) ∧
      (∀ i, m i = i → η i = Homeomorph.refl I) ∧
      ∀ i, m i ≠ i → ∀ t : I, ψ i (η i t) = η (m i) (symm t) := by
  let η (i : Fin n) : I ≃ₜ I :=
    if i ≤ m i then Homeomorph.refl I else symmHomeomorph.trans (ψ (m i))
  have hmne (i : Fin n) (hi : m i ≠ i) : m (m i) ≠ m i := by
    rw [hm i]
    exact Ne.symm hi
  refine ⟨η, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ≤ m i
    · simp only [η, ite_eq_left hi, Homeomorph.refl_apply, id_eq]
    · have hne : m (m i) ≠ m i := hmne i (fun h => hi (by simpa only [h] using (le_rfl : i ≤ i)))
      simpa only [η, ite_eq_right hi, Homeomorph.trans_apply, symmHomeomorph_apply, symm_zero]
        using h1 (m i) hne
  · intro i
    by_cases hi : i ≤ m i
    · simp only [η, ite_eq_left hi, Homeomorph.refl_apply, id_eq]
    · have hne : m (m i) ≠ m i := hmne i (fun h => hi (by simpa only [h] using (le_rfl : i ≤ i)))
      simpa only [η, ite_eq_right hi, Homeomorph.trans_apply, symmHomeomorph_apply, symm_one]
        using h0 (m i) hne
  · intro i hi
    simp only [η, hi, le_refl, ite_true]
  · intro i hne t
    by_cases hi : i ≤ m i
    · have hj : ¬ m i ≤ m (m i) := by
        rw [hm i]
        exact not_le.mpr (lt_of_le_of_ne hi (Ne.symm hne))
      simp only [η, ite_eq_left hi, ite_eq_right hj, Homeomorph.refl_apply, Homeomorph.trans_apply,
        symmHomeomorph_apply, symm_symm, id_eq]
      rw [hm i]
    · have hj : m i ≤ m (m i) := by rw [hm i]; exact (lt_of_not_ge hi).le
      simp only [η, ite_eq_right hi, ite_eq_left hj, Homeomorph.trans_apply, Homeomorph.refl_apply,
        symmHomeomorph_apply, hinv i hne, Homeomorph.apply_symm_apply, id_eq]

open WP.Topology.CyclicArcCircle WP.Topology.StandardPolygonDisk
open WP.Geometry.HyperbolicModel.FiniteCut

/-- Endpoint-fixing parameter changes preserve the FULL cyclic endpoint relation. -/
theorem reparam_cyclicFiber {α : Type*} (τ : Equiv.Perm α) (η : α → I ≃ₜ I)
    (h0 : ∀ a, η a 0 = 0) (h1 : ∀ a, η a 1 = 1) (a b : α × I)
    (h : CyclicFiber τ (a.1, η a.1 a.2) (b.1, η b.1 b.2)) : CyclicFiber τ a b := by
  rcases h with h | h | h
  · have hab := congrArg (fun z : α × I => z.1) h
    change a.1 = b.1 at hab
    have hs : η a.1 a.2 = η b.1 b.2 := congrArg (fun z : α × I => z.2) h
    apply Or.inl
    apply Prod.ext hab
    apply (η a.1).injective
    simpa only [hab] using hs
  · exact Or.inr (Or.inl ⟨(η a.1).injective (h.1.trans (h1 a.1).symm),
      (η b.1).injective (h.2.1.trans (h0 b.1).symm), h.2.2⟩)
  · exact Or.inr (Or.inr ⟨(η a.1).injective (h.1.trans (h0 a.1).symm),
      (η b.1).injective (h.2.1.trans (h1 b.1).symm), h.2.2⟩)

/-- Correct the SAME original p by a genuine disk automorphism. Every new boundary
value is the original arc at its proved endpoint-fixing parameter, including all joins. -/
theorem exists_reparametrized_actual_disk {α : Type} [Fintype α]
    (A : Set ℍ) (hA : IsClosed A) (p : closedBall (0 : ℂ) 1 ≃ₜ A)
    (hpF : ∀ x : closedBall (0 : ℂ) 1, (p x).val ∈ frontier A ↔ x.val ∈ sphere 0 1)
    (τ : Equiv.Perm α) (hτ : τ.IsCycleOn univ) (a0 : α) (arc : α → I → ℍ)
    (hc : ∀ a, Continuous (arc a)) (hj : ∀ a, arc a 1 = arc (τ a) 0)
    (hf : ∀ a b : α × I, arc a.1 a.2 = arc b.1 b.2 → CyclicFiber τ a b)
    (hcover : arcUnion arc = frontier A) (η : α → I ≃ₜ I)
    (h0 : ∀ a, η a 0 = 0) (h1 : ∀ a, η a 1 = 1) :
    ∃ p'' : closedBall (0 : ℂ) 1 ≃ₜ A,
      (∃ aut : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1, p'' = aut.trans p) ∧
      (∀ x : closedBall (0 : ℂ) 1, (p'' x).val ∈ frontier A ↔ x.val ∈ sphere 0 1) ∧
      (∀ x : closedBall (0 : ℂ) 1, (p'' x).val ∈ interior A ↔ x.val ∈ ball 0 1) ∧
      ∀ j : Fin (Fintype.card α), ∀ t : I,
        (p'' (standardDiskArc (Fintype.card α) j t)).val =
          arc (cycleEnumeration τ hτ a0 j) (η (cycleEnumeration τ hτ a0 j) t) := by
  let arc' (a : α) (t : I) := arc a (η a t)
  have hc' (a : α) : Continuous (arc' a) := (hc a).comp (η a).continuous
  have hj' (a : α) : arc' a 1 = arc' (τ a) 0 := by
    change arc a (η a 1) = arc (τ a) (η (τ a) 0)
    rw [h1 a, h0 (τ a)]
    exact hj a
  have hf' (a b : α × I) (h : arc' a.1 a.2 = arc' b.1 b.2) : CyclicFiber τ a b :=
    reparam_cyclicFiber τ η h0 h1 a b (hf _ _ h)
  have hcov' : arcUnion arc' = frontier A := by
    rw [← hcover]
    ext x
    constructor
    · intro hx
      obtain ⟨a, t, rfl⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨a, η a t, rfl⟩
    · intro hx
      obtain ⟨a, t, rfl⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨a, (η a).symm t, by simp only [arc', Homeomorph.apply_symm_apply]⟩
  let E := (circleArcHomeomorph τ hτ a0 arc' hc' hj' hf').trans
    (Homeomorph.setCongr hcov')
  let b : sphere (0 : ℂ) 1 ≃ₜ frontier A :=
    (AddCircle.homeomorphCircle one_ne_zero).symm.trans E
  let p'' := prescribedActualDisk A hA p hpF b
  refine ⟨p'', prescribedActualDisk_factor A hA p hpF b,
    prescribedActualDisk_frontier A hA p hpF b,
    prescribedActualDisk_interior A hA p hpF b, ?_⟩
  intro j t
  change (p'' ⟨(AddCircle.homeomorphCircle one_ne_zero
    (WP.Topology.FiniteCyclicInterval.segmentMap (Fintype.card α) (j, t))).val, _⟩).val = _
  rw [prescribedActualDisk_sphere]
  change (E ((AddCircle.homeomorphCircle one_ne_zero).symm
    (AddCircle.homeomorphCircle one_ne_zero
      (WP.Topology.FiniteCyclicInterval.segmentMap (Fintype.card α) (j, t))))).val = _
  rw [Homeomorph.symm_apply_apply]
  exact circleArcHomeomorph_segment_value τ hτ a0 arc' hc' hj' hf' j t

end WP.Topology.ActualMixedNormalization
