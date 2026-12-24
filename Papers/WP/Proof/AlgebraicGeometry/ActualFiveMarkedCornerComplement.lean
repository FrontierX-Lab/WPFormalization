import Papers.WP.Proof.AlgebraicGeometry.ActualFiveMarkedClosedStratum

/-! Closed strata of the stack of stable rational curves with five labelled sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry.MarkedCurves.FiveChart

open SelectedChart RationalGluing

local notation "C" => Spec (CommRingCat.of ℂ)
local notation "I" => Equiv.Perm (Fin 5)

variable {S T : Scheme.{0}} (p : S ⟶ C) (D : StableMarkedCurveFamily S 0 5)

variable (Y : I → Over S) (e : ∀ π : I, (actualStableMarkedIsomorphismFppfSheaf D
  (cartesianStableFamily (corner ℂ π) p)).obj.RepresentableBy (Y π))


include e in
theorem avoids_iff (s : T ⟶ S) :
    TwoComponents (cartesianStableFamily D s) ↔
      Set.range s ⊆ (⋃ π, Set.range (Y π).hom)ᶜ := by
  have hn {L : Type} [Field L] (z : Spec (CommRingCat.of L) ⟶ T) :
      Nat.card (IrreducibleComponent
        (pullback (cartesianStableFamily D s).prestable.projection z)) =
          Nat.card (IrreducibleComponent (pullback D.prestable.projection (z ≫ s))) :=
    component_count (((cartesianStableFamilyComposition s z).app D).hom.iso)
  constructor
  · rintro h _ ⟨x, rfl⟩ hc
    obtain ⟨π, hx⟩ := Set.mem_iUnion.mp hc
    have ht : x ∈ Set.range (pullback.fst s (Y π).hom) := by
      rw [Scheme.Pullback.range_fst]
      exact hx
    obtain ⟨t, _⟩ := ht
    let Z := pullback s (Y π).hom
    let L := AlgebraicClosure (Z.residueField t)
    let y := Spec.algebraMap (Z.residueField t) L ≫ Z.fromSpecResidueField t
    let z := y ≫ pullback.fst s (Y π).hom
    have h₁ := h L z
    rw [hn] at h₁
    have h₂ := (factors_iff p D Y e (z ≫ s)).mpr ⟨π, y ≫ pullback.snd s (Y π).hom,
      by rw [Category.assoc, ← pullback.condition, ← Category.assoc]⟩
    omega
  intro h L _ _ z
  rw [hn]
  have h₃ := three_for_five D L (z ≫ s)
  by_contra! ha
  obtain ⟨π, u, hu⟩ := (factors_iff p D Y e (z ≫ s)).mp (by omega)
  let t := IsLocalRing.closedPoint L
  exact h ⟨z t, rfl⟩ (Set.mem_iUnion.mpr ⟨π, u t, congrArg (fun f => f t) hu⟩)

include e in
theorem complement {U : Scheme.{0}} (l : U ⟶ S)
    (h : ∀ {V : Scheme.{0}} (s : V ⟶ S), TwoComponents (cartesianStableFamily D s) ↔
      Set.range s ⊆ Set.range l) :
    Set.range l = (⋃ π, Set.range (Y π).hom)ᶜ := by
  refine Set.Subset.antisymm ((avoids_iff p D Y e l).mp ((h l).mpr (Set.Subset.refl _))) ?_
  intro x hx
  let L := AlgebraicClosure (S.residueField x)
  let y := Spec.algebraMap (S.residueField x) L ≫ S.fromSpecResidueField x
  have hy (t : Spec (CommRingCat.of L)) : y t = x := S.fromSpecResidueField_apply x _
  apply (h y).mp _ ⟨IsLocalRing.closedPoint L, hy _⟩
  apply (avoids_iff p D Y e y).mpr
  rintro _ ⟨t, rfl⟩
  rwa [hy]

end WP.AlgebraicGeometry.MarkedCurves.FiveChart
