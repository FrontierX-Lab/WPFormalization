import Papers.WP.Proof.AlgebraicGeometry.ActualBranchPairOfLifts

/-! Two crossing components and their behavior under generalizing maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {X Y : Scheme.{0}}

def Crossing {X : Scheme.{0}} (x : X) : Prop :=
  ∃ a b : X, a ⤳ x ∧ b ⤳ x ∧ ∀ c : X, c ⤳ a → c ⤳ b → False

theorem component_eq_closure (A : IrreducibleComponent X)
    {a c : X} (ha : IsGenericPoint a A.val) (hc : c ⤳ a) :
    A.val = closure {c} := by
  have h : A.val ⊆ closure {c} := by
    rw [← ha.def]
    exact closure_minimal (Set.singleton_subset_iff.mpr hc.mem_closure) isClosed_closure
  exact Set.Subset.antisymm h (A.property.2 isIrreducible_singleton.closure h)

theorem Crossing.of_overlap {x : X} (h : x ∈ irreducibleComponentOverlap X) :
    Crossing x := by
  obtain ⟨A, B, hne, ha, hb⟩ := h
  have hA := A.property.1.isGenericPoint_genericPoint
    (isClosed_of_mem_irreducibleComponents _ A.property)
  have hB := B.property.1.isGenericPoint_genericPoint
    (isClosed_of_mem_irreducibleComponents _ B.property)
  refine ⟨_, _, hA.specializes ha, hB.specializes hb, ?_⟩
  intro c hca hcb
  exact hne (Subtype.ext ((component_eq_closure A hA hca).trans
    (component_eq_closure B hB hcb).symm))

theorem Crossing.lift (f : X ⟶ Y) (hf : GeneralizingMap f)
    {x : X} (h : Crossing (f x)) : Crossing x := by
  obtain ⟨a, b, ha, hb, hd⟩ := h
  obtain ⟨u, hu, hu'⟩ := hf ha
  obtain ⟨v, hv, hv'⟩ := hf hb
  refine ⟨u, v, hu, hv, ?_⟩
  intro c hc hc'
  exact hd (f c) (hu' ▸ hc.map f.continuous) (hv' ▸ hc'.map f.continuous)

theorem Crossing.primes {B : Type} [CommRing B] (m : Ideal B) [hm : m.IsPrime]
    (h : Crossing (X := Spec (CommRingCat.of B)) ⟨m, hm⟩) : TwoBranches m := by
  obtain ⟨a, b, ha, hb, hd⟩ := h
  refine ⟨a.asIdeal, b.asIdeal, a.isPrime, b.isPrime, ?_, ?_, ?_⟩
  · exact (PrimeSpectrum.le_iff_specializes _ _).mpr ha
  · exact (PrimeSpectrum.le_iff_specializes _ _).mpr hb
  intro r hr h₁ h₂
  exact hd ⟨r, hr⟩ ((PrimeSpectrum.le_iff_specializes _ _).mp h₁)
    ((PrimeSpectrum.le_iff_specializes _ _).mp h₂)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
