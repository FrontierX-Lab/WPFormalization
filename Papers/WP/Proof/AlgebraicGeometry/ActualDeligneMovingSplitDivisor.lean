import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneStablePencil

/-! A moving split divisor on the actual stable curve and the induced
exact cut on its logarithmic ring. -/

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

structure Divisor (F : StableMarkedCurveFamily (pt K) g n) (e : ℕ) where
  Z : Scheme.{0}
  finite : Finite ↥Z
  reduced : IsReduced Z
  f : Z ⟶ F.prestable.curve
  closed : IsClosedImmersion f
  lft : LocallyOfFiniteType (f ≫ F.prestable.projection)
  sectionValue : Sections F e
  equation : Equation (opens F) (units F) f sectionValue
  meets : ∀ Z (hZ : Z ∈ irreducibleComponents F.prestable.curve),
      hZ.1.genericPoint ∈ actualZariskiLinePowerSections_nonvanishing
        (opens F) (units F) sectionValue

attribute [local instance] Divisor.finite Divisor.reduced Divisor.closed Divisor.lft

variable [IsAlgClosed K] [CharZero K]

set_option maxHeartbeats 1400000 in
-- Insert the finitely many component generic points in the forbidden locus.
theorem move (hr : 2 < 2 * g + n) (he : 0 < e) (hg : Generated F e)
    (S : Set X) (hS : S.Finite) : ∃ D : Divisor F e, Disjoint S (Set.range D.f) := by
  let _ := stable_noetherian F
  let _ := stable_reduced F
  let _ : IsProper q := F.prestable.proper
  let _ : Finite (irreducibleComponents (X)) :=
    (NoetherianSpace.finite_irreducibleComponents (α := ↥(X))).to_subtype
  let c (Z : irreducibleComponents (X)) := Z.property.1.genericPoint
  obtain ⟨s,t,hA,hV,h⟩ := pair F hr he hg
  obtain ⟨E,hE,hflat,hE₀,hp⟩ := projection q (opens F) (units F) s t (stable_fibre F)
    (unit F) hA hV h
  obtain ⟨a,hf,hrd,hd⟩ := reduced_fibre E (S ∪ Set.range c) (hS.union (Set.finite_range c))
  let f := pullback.fst E (WP.Geometry.ProjectiveLineSpecialPoints.affinePoint K a)
  let _ := point_closed a
  let z := pencil q (opens F) (units F) s t a
  have hz : Equation (opens F) (units F) f z :=
    pencil_equation q (opens F) (units F) s t (unit F) (frame_affine F) hA h E a hE₀ hp
  refine ⟨⟨_,hf,hrd,f,inferInstance,inferInstance,z,hz,?_⟩, hd.mono_left Set.subset_union_left⟩
  intro Z hZ
  apply outside (opens F) (units F) z (unit F) (frame_affine F) f (A).covers hz
  exact Set.disjoint_left.mp hd (Or.inr ⟨⟨Z,hZ⟩,rfl⟩)

namespace Divisor
variable {F} (D : Divisor F e)

abbrev count := Nat.card ↥D.Z

omit [IsAlgClosed K] [CharZero K] in
theorem support_finite : (Set.range D.f).Finite := Set.finite_range D.f

def index : Fin D.count ≃ ↥D.Z := (Finite.equivFin ↥D.Z).symm

def toCut : Symbol.Cut F e D.count := cut F D.f D.sectionValue D.equation D.index

theorem good (hr : 2 < 2 * g + n) (he : 0 < e) : Symbol.Good D.toCut :=
  Split.good F D.f D.sectionValue D.equation D.index hr
    (affine_section F hr D.sectionValue he) D.meets

end Divisor

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
