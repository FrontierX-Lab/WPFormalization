import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopNormalizedLift

/-! Extend uniquely across points which map to the new node and are smooth on the source. -/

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

local notation "D" => (P.f.equalizer P.l)
local notation "p" => Spec.algebraMap D P.ring
local notation "z" => actualPinchOriginResidue P.f P.l

open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 Opposite

theorem same_off (f g : Z ⟶ X) (he : f ≫ P.m = g ≫ P.m)
    (h : ∀ x, (f ≫ P.m) x ≠ P.origin) : f = g := by
  have hr : Set.range (f ≫ P.m) ⊆ Set.range P.w := by
    rintro _ ⟨x,rfl⟩
    exact P.off_origin (h x)
  let v := IsOpenImmersion.lift P.w _ hr
  have hv : f ≫ P.m = v ≫ P.w := (IsOpenImmersion.lift_fac _ _ _).symm
  have ht := P.local_id.lift_snd f v hv
  have hs := P.local_id.lift_snd g v (he.symm.trans hv)
  rw [Category.comp_id] at ht hs
  exact (P.local_id.lift_fst f v hv).symm.trans
    ((congrArg (· ≫ P.V.ι) (ht.trans hs.symm)).trans (P.local_id.lift_fst _ _ _))

theorem lift [IsReduced Z] [IsNoetherian Z] (s : Z ⟶ pt K)
    (c : Z ⟶ P.Y) (h : ∀ y : genericPoints Z, c y.val ≠ P.origin)
    (ht : ∀ x, c x = P.origin → SmoothAt s x) : ∃ u : Z ⟶ X, u ≫ P.m = c := by
  let U := actualNodalSmoothComplement s
  let V := c ⁻¹ᵁ P.w.opensRange
  have hc : Set.range U.ι ∪ Set.range V.ι = Set.univ := by
    rw [Scheme.Opens.range_ι,Scheme.Opens.range_ι]
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : c x = P.origin
    · left
      change x ∉ Set.range (actualNodalSingularι s)
      rw [actualNodalSingularι_range]
      exact fun hn => hn (ht x hx)
    exact Or.inr (P.off_origin hx)
  obtain ⟨u,hu⟩ := P.smooth_lift s c h
  have hr : Set.range (V.ι ≫ c) ⊆ Set.range P.w := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  let v := IsOpenImmersion.lift P.w _ hr ≫ P.V.ι
  have hv : v ≫ P.m = V.ι ≫ c := by
    unfold v
    rw [Category.assoc,P.unchanged]
    exact IsOpenImmersion.lift_fac _ _ _
  let l := Z.homOfLE (show U ⊓ V ≤ U from inf_le_left)
  let r := Z.homOfLE (show U ⊓ V ≤ V from inf_le_right)
  have hl : l ≫ U.ι = (U ⊓ V : Z.Opens).ι := Z.homOfLE_ι _
  have hr' : r ≫ V.ι = (U ⊓ V : Z.Opens).ι := Z.homOfLE_ι _
  have hh : l ≫ u = r ≫ v := by
    apply P.same_off
    · rw [Category.assoc,Category.assoc,hu,hv,← Category.assoc,← Category.assoc r,hl,hr']
    intro x
    rw [Category.assoc,hu,← Category.assoc,hl]
    exact (P.mem_off _).mp x.property.2
  obtain ⟨m,hm,hm'⟩ := glue _ _ hc (isPullback_opens_inf U V) u v hh
  refine ⟨m,ext _ _ hc ?_ ?_⟩
  · rw [← Category.assoc,hm,hu]
  rw [← Category.assoc,hm',hv]

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
