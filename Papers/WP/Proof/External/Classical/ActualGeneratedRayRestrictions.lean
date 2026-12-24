import Papers.WP.Proof.External.Classical.ActualTrivialPairingFromTwoPowers

/-! Positive systems may be specified only along the rays actually tested.
A class assignment to all inverse lines is unnecessary. -/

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

variable {T : Scheme.{0}}
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

variable {J : CartierPairing A q} {C : InverseLineClasses J} {x y : A}

/-- One positive multiple and each of its positive powers have a generating
system with the indicated restriction identity. Neither the representatives
nor their gluing maps need to be chosen compatibly. -/
def GeneratedRay (J : CartierPairing A q) (x : A) : Prop :=
  ∃ a : ℕ, 0 < a ∧ ∀ n : ℕ, 0 < n →
    ∃ L : W.Modules, HasGeneratedCharts q L ∧ J.represents L (((n * a : ℕ) : ℝ) • x)

/-- The ray condition follows from the previous global class input. -/
theorem HasGeneratedMultiple.ray (h : HasGeneratedMultiple C x) : GeneratedRay J x := by
  obtain ⟨a, D, ha, hd, hD⟩ := h
  refine ⟨a, ha, fun n hn => ⟨_, hd.positive hn, ?_⟩⟩
  rw [← hd.positive_class hD n]
  exact C.restrict (hd.positive hn).cover.frames

/-- A single ray already controls the unit class on all test schemes. -/
theorem GeneratedRay.trivial [IsProper q] (h : GeneratedRay J x) :
    J.represents (unit W) 0 := by
  obtain ⟨a, _, h⟩ := h
  obtain ⟨D, _, hd⟩ := h 1 zero_lt_one
  obtain ⟨F, _, hf⟩ := h 2 (by decide)
  rw [one_mul] at hd
  rw [two_mul, Nat.cast_add, add_smul] at hf
  exact CartierPairing.trivial_from_double hd hf

theorem GeneratedRay.synchronize (hx : GeneratedRay J x) (hy : GeneratedRay J y) :
    ∃ (n : ℕ) (D F : W.Modules), 0 < n ∧ HasGeneratedCharts q D ∧ HasGeneratedCharts q F ∧
      J.represents D ((n : ℝ) • x) ∧ J.represents F ((n : ℝ) • y) := by
  obtain ⟨a, ha, hs⟩ := hx
  obtain ⟨b, hb, ht⟩ := hy
  obtain ⟨D, hd, hD⟩ := hs b hb
  obtain ⟨F, hf, hF⟩ := ht a ha
  rw [Nat.mul_comm a b] at hF
  exact ⟨b * a, D, F, Nat.mul_pos hb ha, hd, hf, hD, hF⟩

end WP.NefFoundations
