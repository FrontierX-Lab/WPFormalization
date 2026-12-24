import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFiniteZeroDivisor
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneDisjointOpen

/-! For a split divisor the nonzero evaluation product is equivalent
to disjointness of the original closed subschemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {X Y Z : Scheme.{0}} {ι : Type}

namespace Vanishing

attribute [local instance] Divisor.finite Divisor.reduced Divisor.closed Divisor.lft

variable {K : Type} [Field K] [IsAlgClosed K] {g n d e : ℕ}
    {F : StableMarkedCurveFamily (pt K) g n} (C : Divisor F d) (D : Divisor F e)
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "q" => F.prestable.projection
local notation "O" => opens F
local notation "U" => units F

omit [IsAlgClosed K] in
theorem supported {x : F.prestable.curve} (hx : x ∈ Set.range C.f) :
    x ∉ actualZariskiLinePowerSections_nonvanishing O U C.sectionValue := by
  intro hn
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hn
  have h : x ∈ W O i := F.prestable.curve.basicOpen_le _ hi
  have he : C.f.ker.ideal ⟨W O i, frame_affine F i⟩ = Ideal.span {C.sectionValue.val i} := by
    rw [Scheme.Hom.ker_apply]
    ext a
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact C.equation.kernel i a
  have hm : x ∈ (C.f.ker.support : Set F.prestable.curve) := by
    rw [Scheme.Hom.support_ker, C.f.isClosedEmbedding.isClosed_range.closure_eq]
    exact hx
  exact (local_support C.f.ker (frame_affine F i) _ he h).mp hm hi

theorem disjoint (h : Symbol.Apart C.toCut D.toCut) : Disjoint (Set.range C.f) (Set.range D.f) := by
  apply Set.disjoint_left.mpr
  rintro _ hc ⟨x,rfl⟩
  obtain ⟨i,rfl⟩ := D.index.surjective x
  have he : D.toCut.eval i C.toCut.eqn ≠ 0 :=
    Finset.prod_ne_zero_iff.mp h.left.ne_zero i (Finset.mem_univ _)
  apply supported C hc
  exact (nonzero q O U D.f (A).covers (unit F) (D.index i) C.sectionValue).mp he

theorem support_eq (v : actualStablePowerPiece F d) (h : C.toCut.eqn = v.val) :
    ((ideal F v).support : Set F.prestable.curve) = Set.range C.f := by
  rw [ideal_of_divisor F v C h, Scheme.Hom.support_ker,
    C.f.isClosedEmbedding.isClosed_range.closure_eq]

end Vanishing

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
