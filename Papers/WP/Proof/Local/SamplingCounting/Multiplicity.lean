import Papers.WP.Proof.Local.Representation.Chabauty
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.GiryMonad

noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory TopologicalSpace
open scoped ENNReal
namespace WP.V5.Local.SamplingCounting
open WP.V5.Local WP.V5.Local.Representation

/-- Multiplicity in an OPEN set is lower-semicontinuous for the literal
hit-open Chabauty topology. This assertion uses no discreteness or chosen
subgroup enumeration. -/
theorem isOpen_nat_le_open_count (U : Set PSL2) (hU : IsOpen U) (n : ℕ) :
    IsOpen {Gamma : SubgroupState | (n : ℕ∞) ≤ ((Gamma.group : Set PSL2) ∩ U).encard} := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro Gamma hGamma
  obtain ⟨t, ht, hcard⟩ := Set.exists_subset_encard_eq hGamma
  have htfin : t.Finite := Set.finite_of_encard_eq_coe hcard
  let : Fintype t := htfin.fintype
  obtain ⟨V, hV, hd⟩ := htfin.t2_separation
  let O : Set SubgroupState := ⋂ x : t, hit (V x.val ∩ U)
  have hO : IsOpen O := isOpen_iInter_of_finite fun x =>
    isOpen_generateFrom_of_mem (Or.inl ⟨V x.val ∩ U, (hV x.val).2.inter hU, rfl⟩)
  have hGammaO : Gamma ∈ O := by
    simp only [O, mem_iInter]
    intro x
    exact ⟨x.val, (ht x.property).1, (hV x.val).1, (ht x.property).2⟩
  apply Filter.mem_of_superset (hO.mem_nhds hGammaO)
  intro Gamma' hGamma'
  change (n : ℕ∞) ≤ ((Gamma'.group : Set PSL2) ∩ U).encard
  have hex : ∀ x : t, ∃ a : PSL2, a ∈ Gamma'.group ∧ a ∈ V x.val ∩ U := by
    intro x
    exact (mem_iInter.mp hGamma' x)
  choose p hp using hex
  have hpInj : Function.Injective p := by
    intro x y heq
    apply Subtype.ext
    by_contra hne
    have hh := hd x.property y.property hne
    exact (Set.disjoint_left.mp hh) (hp x).2.1 (heq ▸ (hp y).2.1)
  have hmap : Set.MapsTo p univ ((Gamma'.group : Set PSL2) ∩ U) :=
    fun x _ => ⟨(hp x).1, (hp x).2.2⟩
  have hle := Set.encard_le_encard_of_injOn hmap hpInj.injOn
  have he : (univ : Set t).encard = t.encard := by rw [Set.encard_univ]; rfl
  simpa only [he, hcard] using hle

end WP.V5.Local.SamplingCounting
