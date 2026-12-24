import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopFibres

/-! The surviving marks remain disjoint smooth sections of the pinched curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
namespace Pinch

variable {q : X ⟶ pt K} {a b : pt K ⟶ X} (P : Pinch q a b)

theorem off_injective : Set.InjOn P.m (P.V : Set X) := by
  intro x hx y hy he
  have ht : P.w ⟨x,hx⟩ = P.w ⟨y,hy⟩ := by rw [← P.unchanged]; exact he
  exact congrArg Subtype.val (P.w.isOpenEmbedding.injective ht)

theorem smooth_image {u : Z ⟶ X} [IsOpenImmersion u] (h : Set.range u ⊆ P.V) :
    IsOpenImmersion (u ≫ P.m) := by
  have hr : Set.range u ⊆ Set.range P.V.ι := by rw [Scheme.Opens.range_ι]; exact h
  let v := IsOpenImmersion.lift P.V.ι u hr
  have he : v ≫ P.V.ι = u := IsOpenImmersion.lift_fac _ _ _
  have ht : u ≫ P.m = v ≫ P.w := by rw [← he,Category.assoc,P.unchanged]
  have hi : IsOpenImmersion (v ≫ P.V.ι) := he.symm ▸ (inferInstance : IsOpenImmersion u)
  let _ := IsOpenImmersion.of_comp v P.V.ι
  rw [ht]
  infer_instance

def smooth_section (s : pt K ⟶ X) (h : s o ∈ P.V)
    (N : SmoothSectionNeighbourhood q s) : SmoothSectionNeighbourhood P.d (s ≫ P.m) := by
  let _ := N.open_j
  let _ := N.smooth
  let U := N.j ⁻¹ᵁ P.V
  have hr : Set.range N.sectionLift ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨u,rfl⟩
    change N.j (N.sectionLift u) ∈ P.V
    rw [← Scheme.Hom.comp_apply,N.factor,Subsingleton.elim u o]
    exact h
  let t := IsOpenImmersion.lift U.ι N.sectionLift hr
  have ht : t ≫ U.ι = N.sectionLift := IsOpenImmersion.lift_fac _ _ _
  refine {
    U := U.toScheme
    j := (U.ι ≫ N.j) ≫ P.m
    open_j := P.smooth_image ?_
    sectionLift := t
    factor := ?_
    smooth := ?_ }
  · rintro _ ⟨x,rfl⟩
    exact x.property
  · rw [← Category.assoc,← Category.assoc,ht,N.factor]
  rw [Category.assoc,P.over_base,Category.assoc]
  infer_instance

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
