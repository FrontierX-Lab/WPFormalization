import Papers.WP.Proof.AlgebraicGeometry.ActualClutchCollisionLine
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteCurveComponentOverlaps

/-! A closed projective line in a one-dimensional fibre is a whole component. -/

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

open Order TopologicalSpace

private theorem irreducible_closed_subcomponent_subsingleton {T : Type*} [TopologicalSpace T]
    [T0Space T] (hd : topologicalKrullDim T = 1) {A Z : Set T}
    (hAc : IsClosed A) (hAi : IsIrreducible A) (hZc : IsClosed Z) (hZi : IsIrreducible Z)
    (hAZ : A ⊂ Z) : A.Subsingleton := by
  intro x hx y hy
  have hxA : closure ({x} : Set T) ⊆ A :=
    closure_minimal (Set.singleton_subset_iff.mpr hx) hAc
  have hyA : closure ({y} : Set T) ⊆ A :=
    closure_minimal (Set.singleton_subset_iff.mpr hy) hAc
  have hEq (z : T) : closure ({z} : Set T) ⊆ A → closure ({z} : Set T) = A := by
    intro hz
    by_contra hNe
    let B : IrreducibleCloseds T :=
      ⟨closure {z},isIrreducible_singleton.closure,isClosed_closure⟩
    let C : IrreducibleCloseds T := ⟨A,hAi,hAc⟩
    let D : IrreducibleCloseds T := ⟨Z,hZi,hZc⟩
    have hBC : B < C := lt_of_le_of_ne hz (fun h => hNe (congrArg (fun x : IrreducibleCloseds T =>
      (x : Set T)) h))
    have hCD : C < D := hAZ
    let p₀ : LTSeries (IrreducibleCloseds T) := RelSeries.singleton _ B
    let p : LTSeries (IrreducibleCloseds T) :=
      (p₀.snoc C hBC).snoc D (by simpa using hCD)
    have h := p.length_le_krullDim
    change (p.length : WithBot ℕ∞) ≤ topologicalKrullDim T at h
    rw [hd] at h
    simp [p,p₀] at h
  exact (show IsGenericPoint x A from hEq x hxA).eq (show IsGenericPoint y A from hEq y hyA)

theorem line_component (j : L ⟶ X) [IsClosedImmersion j]
    (hd : topologicalKrullDim X = 1) (hne : ¬ (Set.range j).Subsingleton) :
    Set.range j ∈ irreducibleComponents X := by
  let _ : IrreducibleSpace L := ProjectiveLineGeometry.projectiveLine_irreducible K
  have h : IsIrreducible (Set.range j) := by
    rw [← Set.image_univ]
    exact ((irreducibleSpace_def _).mp inferInstance).image _ j.continuous.continuousOn
  refine ⟨h, ?_⟩
  intro Z hZ hle
  by_contra hbad
  exact hne (irreducible_closed_subcomponent_subsingleton hd
    j.isClosedEmbedding.isClosed_range h isClosed_closure hZ.closure
    ⟨hle.trans subset_closure, fun he => hbad (subset_closure.trans he)⟩)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
