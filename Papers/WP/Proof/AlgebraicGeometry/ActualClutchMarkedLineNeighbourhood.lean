import Papers.WP.Proof.AlgebraicGeometry.ActualClutchProjectiveComponent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFieldMarkLiftOnComponent
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalComponentSingleLocus
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentExistsSpecialPoint

/-! A closed line through a smooth marking is unchanged near that marking. -/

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

theorem smooth_single_component [CharZero K] [IsReduced X] [IsNoetherian X]
    [Finite (IrreducibleComponent X)] (q : X ⟶ pt K) [LocallyOfFiniteType q]
    (Z : IrreducibleComponent X) (x : X) (hx : x ∈ Z.val) (hs : SmoothAt q x) :
    x ∈ actualSingleComponentOpen Z := by
  let _ : Nonempty (IrreducibleComponent X) := ⟨Z⟩
  let _ := Fintype.ofFinite (IrreducibleComponent X)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_pos (α := IrreducibleComponent X)).ne'
  let e := (finCongr hm.symm).trans (Fintype.equivFin (IrreducibleComponent X)).symm
  apply (mem_actualSingleComponentOpen_iff Z x).mpr
  intro W hw hxw
  have h := actualDistinctCurveComponents_inter_subset_singular q e (e.symm W) (e.symm Z)
    (fun he => hw (e.symm.injective he))
  rw [e.apply_symm_apply, e.apply_symm_apply, actualNodalSingularι_range] at h
  exact h ⟨hxw,hx⟩ hs

theorem marked_line_open [IsAlgClosed K] [CharZero K]
    (F : StableMarkedCurveFamily (pt K) g n) [IsReduced F.prestable.curve]
    [IsNoetherian F.prestable.curve] (i : Fin n) (j : L ⟶ F.prestable.curve)
    [IsClosedImmersion j] (hD : topologicalKrullDim F.prestable.curve = 1)
    (hne : ¬ (Set.range j).Subsingleton) (v : pt K ⟶ L) (hv : v ≫ j = F.prestable.marks i) :
    ∃ B : F.prestable.curve.Opens, IsIso (j ∣_ B) ∧ ∀ w, F.prestable.marks i w ∈ B := by
  let _ : IsProper F.prestable.projection := F.prestable.proper
  let _ : Finite (IrreducibleComponent F.prestable.curve) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let Z : IrreducibleComponent F.prestable.curve := ⟨_,line_component j hD hne⟩
  let B := actualSingleComponentOpen Z
  let _ : Surjective (j ∣_ B) := by
    constructor
    intro y
    obtain ⟨x,hx⟩ := actualSingleComponentOpen_subset Z y.property
    let w : (j ⁻¹ᵁ B).toScheme := ⟨x,show j x ∈ B from hx.symm ▸ y.property⟩
    refine ⟨w,Subtype.ext ?_⟩
    change ((j ∣_ B) ≫ B.ι) w = _
    rw [morphismRestrict_ι]
    exact hx
  refine ⟨B,isIso_of_isClosedImmersion_of_surjective _,?_⟩
  intro w
  rw [Subsingleton.elim w (IsLocalRing.closedPoint K)]
  have hm : F.prestable.marks i (IsLocalRing.closedPoint K) ∈ Z.val :=
    ⟨v (IsLocalRing.closedPoint K),congrArg
      (fun f : pt K ⟶ F.prestable.curve => f (IsLocalRing.closedPoint K)) hv⟩
  exact smooth_single_component F.prestable.projection Z _ hm
    (actualStableFieldMark_lift_on_normalizedComponent F i Z hm).2

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
