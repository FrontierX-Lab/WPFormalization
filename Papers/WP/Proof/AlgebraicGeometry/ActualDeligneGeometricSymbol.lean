import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMovingSplitDivisor

/-! Two disjoint moving divisors furnish all four determinant bases
of a Deligne symbol, with direct control of the forbidden locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {K : Type} [Field K] {g n k d e : ℕ}
    (F : StableMarkedCurveFamily (pt K) g n)
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve

local notation "nv" => actualZariskiLinePowerSections_nonvanishing (opens F) (units F)

attribute [local instance] Divisor.finite Divisor.reduced Divisor.closed Divisor.lft

open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable [IsAlgClosed K]

namespace Divisor

variable {F} {C : Divisor F e} {D : Divisor F d}

theorem along_unit (h : Disjoint (Set.range C.f) (Set.range D.f)) :
    IsUnit (along C.toCut D.toCut) := by
  apply isUnit_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply (nonzero F.prestable.projection (opens F) (units F) D.f
    (actualStableLogarithmicFiniteFrames_arbitraryBase F).covers (unit F) (D.index i)
    C.sectionValue).mpr
  apply outside (opens F) (units F) C.sectionValue (unit F) (frame_affine F) C.f
    (actualStableLogarithmicFiniteFrames_arbitraryBase F).covers C.equation
  exact Set.disjoint_left.mp h.symm ⟨_,rfl⟩

theorem apart (h : Disjoint (Set.range C.f) (Set.range D.f)) : Apart C.toCut D.toCut :=
  ⟨along_unit h, along_unit h.symm⟩

end Divisor

variable [CharZero K]

set_option maxHeartbeats 1200000 in
-- Respect the ranks of the original determinant frames and the actual split loci.
theorem geometric_symbol (hr : 2 < 2 * g + n) (h₂ : Generated F 2) (h₃ : Generated F 3)
    (x : Triple F) (S : Set X) (hS : S.Finite) :
    ∃ (C : Divisor F 3) (D : Divisor F 2) (p : Data x C.count D.count),
      p.cubic = C.toCut ∧ p.quad = D.toCut ∧ Good p.cubic ∧ Good p.quad ∧
      Apart p.cubic p.quad ∧ Disjoint S (Set.range C.f ∪ Set.range D.f) := by
  obtain ⟨C,hC⟩ := move F hr (e := 3) (by decide) h₃ S hS
  obtain ⟨D,hD⟩ := move F hr (e := 2) (by decide) h₂ (S ∪ Set.range C.f) (hS.union C.support_finite)
  have hc := C.good hr (by decide)
  have hd := D.good hr (by decide)
  obtain ⟨c5⟩ := hc.columns x.two (m := 5) rfl (by decide) (by decide)
  obtain ⟨c6⟩ := hc.columns x.three (m := 6) rfl (by decide) (by decide)
  obtain ⟨q5⟩ := hd.columns x.three (m := 5) rfl (by decide) (by decide)
  obtain ⟨q6⟩ := hd.columns x.four (m := 6) rfl (by decide) (by decide)
  exact ⟨C,D,⟨C.toCut,D.toCut,c5,c6,q5,q6⟩,rfl,rfl,hc,hd,
    Divisor.apart (hD.mono_left Set.subset_union_right),
    Set.disjoint_union_right.mpr ⟨hC,hD.mono_left Set.subset_union_left⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
