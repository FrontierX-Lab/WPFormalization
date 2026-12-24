import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneHighChart
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCommonAuxiliary

/-! Four geometric divisors with pairwise disjoint support at the prescribed
centre, lifted together with nonvanishing coefficient to the affine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {a b d g k m n r s t l : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

open ComplexEtale

local notation:max "pt " K:max => Spec (CommRingCat.of K)

structure Pair {Y : StableMarkedCurveFamily (pt ℂ) g n} (X : Triple Y) where
  C : Split.Divisor Y 3
  Q : Split.Divisor Y 2
  H : Split.Divisor Y 3
  I : Split.Divisor Y 2
  data : Data X C.count Q.count
  cubic : data.cubic = C.toCut
  quad : data.quad = Q.toCut
  main : Apart data.cubic data.quad
  aux : Apart H.toCut I.toCut
  cross : data.Allowed H.toCut I.toCut
  separated : Disjoint (Set.range C.f ∪ Set.range Q.f) (Set.range H.f ∪ Set.range I.f)

attribute [local instance] Split.Divisor.finite

theorem pair_away {Y : StableMarkedCurveFamily (pt ℂ) g n} (X : Triple Y) (hr : 2 < 2 * g + n)
    (S : Set Y.prestable.curve) (hS : S.Finite) :
    ∃ p : Pair X, Disjoint S (Set.range p.C.f ∪ Set.range p.Q.f ∪
      (Set.range p.H.f ∪ Set.range p.I.f)) := by
  obtain ⟨C,Q,p,hc,hq,gc,gq,ha,hp⟩ := Split.split_symbol Y hr X S hS
  obtain ⟨V,hV,hv⟩ := Split.avoid_data hr p gc gq
  let U := Set.range C.f ∪ Set.range Q.f
  have hU : U.Finite := (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨H,I,t,hh,hi,_,_,ht,ha'⟩ :=
    Split.split_symbol Y hr X ((S ∪ U) ∪ V) ((hS.union hU).union hV)
  rw [hh,hi] at ht
  obtain ⟨h',hv'⟩ := Set.disjoint_union_left.mp ha'
  obtain ⟨hs,hu⟩ := Set.disjoint_union_left.mp h'
  exact ⟨⟨C,Q,H,I,p,hc,hq,ha,ht,hv _ _ hv',hu⟩,Set.disjoint_union_right.mpr ⟨hp,hs⟩⟩

variable {S : Scheme.{0}} {G : StableMarkedCurveFamily S g n}
    (p : pt R ⟶ S) (X : TripleFrame G) (B : High (cartesianStableFamily G p))
    (z : Point (pt R))

structure Seed where
  pair : Pair (X.read (z ≫ p))
  terms : Terms (cartesianStableFamily G p) pair.C.count pair.Q.count
  reads : terms.reads (specialize G p z) pair.data pair.H.toCut pair.I.toCut
  nonzero : (Spec.preimage z).hom (terms.den p X B) ≠ 0

theorem seed (hr : 2 < 2 * g + n) (π : S ⟶ pt ℂ) (hz : z ≫ p ≫ π = 𝟙 _) :
    Nonempty (Seed p X B z) := by
  obtain ⟨b,_⟩ := pair_away (X.read (z ≫ p)) hr ∅ Set.finite_empty
  obtain ⟨L,hL,hD⟩ := affine_centre p X B z (point_surj z (p ≫ π) hz) b.cross
  exact ⟨⟨b,L,hL,hD⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
