import Papers.WP.Proof.AlgebraicGeometry.ActualClutchMarkedLineNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothRationalStalkPrincipal
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenNodalFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSectionProjSurjective
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! An integral neighbourhood of a geometric mark with its valuation stalk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable StableMarkedFamilyOver

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {S T X Y U V : Scheme.{0}} {g n : ℕ}

open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints

variable {K : Type} [Field K] {W Z : Scheme.{0}}
local notation "L" => projectiveLine K
local notation "π" => NonzeroProjectiveLine.lineStructureMorphism K


open TopologicalSpace WP.Geometry.ComponentStability WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange

local notation "P" => Scheme.Modules.pullback

theorem integral_single_component [IsReduced Y] (U : Y.Opens)
    (Z : IrreducibleComponent Y) (hu : (U : Set Y).Nonempty) (hs : (U : Set Y) ⊆ Z.val) :
    IsIntegral U.toScheme := by
  have h : IsIrreducible (U : Set Y) := by
    refine ⟨hu,?_⟩
    intro a b ha hb hau hbu
    obtain ⟨x,hx,hax⟩ := hau
    obtain ⟨y,hy,hby⟩ := hbu
    obtain ⟨z,_,⟨hz,haz⟩,_,hbz⟩ := Z.property.1.2 _ _ (U.2.inter ha) (U.2.inter hb)
      ⟨x,hs hx,hx,hax⟩ ⟨y,hs hy,hy,hby⟩
    exact ⟨z,hz,haz,hbz⟩
  let _ : IrreducibleSpace U.toScheme := isIrreducible_iff_irreducibleSpace.mp h
  exact isIntegral_of_irreducibleSpace_of_isReduced U.toScheme

theorem stable_mark_dense (F : StableMarkedCurveFamily S g n) (i : Fin n) :
    Dense (Set.range (F.prestable.marks i))ᶜ := by
  let _ := F.prestable.connected
  let _ := stableMarked_section_isClosedImmersion F i
  have h := actualCurveSection_offSupport_dense F.prestable.projection (F.prestable.marks i)
    (F.prestable.section_eq i) (fun y =>
      (F.prestable.geometricFibres (S.residueField y) (S.fromSpecResidueField y)).dimension)
  rw [Scheme.Hom.support_ker, (F.prestable.marks i).isClosedEmbedding.isClosed_range.closure_eq]
    at h
  exact h

set_option maxHeartbeats 1000000 in
-- Work on the open belonging to the unique irreducible component at the mark.
theorem stable_mark_valuation [IsAlgClosed K] [CharZero K]
    (F : StableMarkedCurveFamily (pt K) g n) [IsReduced F.prestable.curve]
    [IsNoetherian F.prestable.curve] (i : Fin n) :
    ∃ (U : F.prestable.curve.Opens) (_ : IsIntegral U.toScheme) (z : U.toScheme),
      ValuationRing (U.toScheme.presheaf.stalk z) ∧ Set.range (F.prestable.marks i) = {U.ι z} := by
  let _ := stableMarked_section_isClosedImmersion F i
  let _ := F.prestable.proper
  let s := F.prestable.marks i
  let x := s (IsLocalRing.closedPoint K)
  let _ : Finite (IrreducibleComponent F.prestable.curve) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  have hx' : x ∈ ⋃₀ irreducibleComponents F.prestable.curve := by
    rw [sUnion_irreducibleComponents]
    exact Set.mem_univ _
  obtain ⟨W,hW,hZ⟩ := hx'
  let Z : IrreducibleComponent F.prestable.curve := ⟨W,hW⟩
  have hx := (actualStableFieldMark_lift_on_normalizedComponent F i Z hZ).2
  let U := actualSingleComponentOpen Z
  have hm : x ∈ U := smooth_single_component F.prestable.projection Z x hZ hx
  let _ := integral_single_component U Z ⟨x,hm⟩ (actualSingleComponentOpen_subset Z)
  let z : U.toScheme := ⟨x,hm⟩
  have he : Set.range s = {U.ι z} := by
    ext w
    constructor
    · rintro ⟨y,rfl⟩
      exact congrArg s (Subsingleton.elim y (IsLocalRing.closedPoint K))
    rintro rfl
    exact Set.mem_range_self (IsLocalRing.closedPoint K)
  refine ⟨U,inferInstance,z,?_,he⟩
  have hc : IsClosed ({U.ι z} : Set F.prestable.curve) :=
    he ▸ s.isClosedEmbedding.isClosed_range
  have hz : IsClosed ({z} : Set U.toScheme) := by
    have h : U.ι ⁻¹' {U.ι z} = ({z} : Set U.toScheme) := by
      ext w
      exact U.ι.isOpenEmbedding.injective.eq_iff
    rw [← h]
    exact hc.preimage U.ι.continuous
  have hp := actualSmoothAt_closedPoint_maximalIdeal_isPrincipal
    (U.ι ≫ F.prestable.projection) z hz (smoothAt_openImmersion _ U.ι hx)
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
    (U.toScheme.presheaf.stalk z)).out 5 2).mp hp

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
