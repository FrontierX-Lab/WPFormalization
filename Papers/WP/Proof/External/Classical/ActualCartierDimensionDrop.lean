import Papers.WP.Proof.External.Classical.ActualGeneratedCurvePairingZero
import Papers.WP.Proof.AlgebraicGeometry.ActualProjClosedComponentAvoidance

/-! A regular Cartier equation forces the dimension upper bound to drop on integral slices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {J : CartierPairing A q} {x y : A}
    {T R S : Scheme.{0}} {t : T ⟶ W}

variable [IsIntegral T] (v : R ⟶ T) [IsClosedImmersion v]

/-- A genuine Cartier divisor on an integral scheme cannot contain the full support. -/
theorem cartier_proper_support (hv : CartierEquations v) : Set.range v ≠ Set.univ := by
  let x := genericPoint ↥T
  obtain ⟨U, r, hx, he, hr⟩ := hv x
  let _ : Nonempty U.val := ⟨⟨x, hx⟩⟩
  intro h
  have hi := v.ker.coe_support_inter U
  rw [he, T.zeroLocus_span, T.zeroLocus_singleton, Scheme.Hom.support_ker,
    v.isClosedEmbedding.isClosed_range.closure_eq, h, Set.univ_inter] at hi
  have hb : T.basicOpen r = ⊥ := by
    apply bot_unique
    intro y hy
    have hu := T.basicOpen_le r hy
    have hn : y ∈ (↑(T.basicOpen r) : Set T)ᶜ ∩ U.val := hi ▸ hu
    exact (hn.1 hy).elim
  have hr' := eq_zero_of_basicOpen_eq_bot r hb
  exact one_ne_zero (hr 1 (by rw [one_mul, hr']))

/-- Only an upper dimension bound on the integral source is used. -/
theorem cartier_dimension_drop (hv : CartierEquations v) {n : ℕ}
    (h : topologicalKrullDim T ≤ ((n + 1 : ℕ) : WithBot ℕ∞)) : topologicalKrullDim R ≤ ↑n := by
  have hd : topologicalKrullDim (Set.range v) < ((n + 1 : ℕ) : WithBot ℕ∞) := by
    apply actualClosedSubspace_dimension_lt_of_noComponent v.isClosedEmbedding.isClosed_range h
    intro Z hz
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hz
    exact fun hs => cartier_proper_support v hv (Set.eq_univ_of_univ_subset (hz ▸ hs))
  have he := v.isClosedEmbedding.isEmbedding.toHomeomorph.isInducing.topologicalKrullDim_le
  have hb := Order.krullDim_lt_coe_iff.mp (he.trans_lt hd)
  exact iSup_le fun p => Nat.cast_le.mpr (Nat.le_of_lt_succ (hb p))

end WP.NefFoundations
