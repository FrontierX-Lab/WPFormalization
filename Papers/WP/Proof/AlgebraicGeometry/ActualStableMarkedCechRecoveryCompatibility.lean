import Papers.WP.Proof.AlgebraicGeometry.StableMarkedSplitDescent

/-! Recover the given original marked Čech transition from equality
on the recovered total scheme and the actual overlap base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem iteratedCartesianHom_ext
    {S T U X Z : Scheme.{0}} (p : X ⟶ S) (u : T ⟶ S) (r : U ⟶ T)
    {a b : Z ⟶ pullback (pullback.snd p u) r}
    (hX : a ≫ pullback.fst (pullback.snd p u) r ≫ pullback.fst p u =
      b ≫ pullback.fst (pullback.snd p u) r ≫ pullback.fst p u)
    (hU : a ≫ pullback.snd (pullback.snd p u) r = b ≫ pullback.snd (pullback.snd p u) r) :
    a = b := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simpa only [Category.assoc] using hX
    · calc
        (a ≫ pullback.fst (pullback.snd p u) r) ≫ pullback.snd p u =
            (a ≫ pullback.snd (pullback.snd p u) r) ≫ r := by
          rw [Category.assoc, pullback.condition, Category.assoc]
        _ = (b ≫ pullback.snd (pullback.snd p u) r) ≫ r :=
          congrArg (fun f => f ≫ r) hU
        _ = (b ≫ pullback.fst (pullback.snd p u) r) ≫ pullback.snd p u := by
          symm
          rw [Category.assoc, pullback.condition, Category.assoc]
  · exact hU

variable {S T : Scheme.{0}} {g n : ℕ} (u : T ⟶ S)
    (F : StableMarkedCurveFamily S g n) (G : StableMarkedCurveFamily T g n)

local notation "leftLeg" => pullback.fst u u
local notation "rightLeg" => pullback.snd u u
local notation "sourceProjection" => G.prestable.projection
local notation "recoveredProjection" => F.prestable.projection

set_option maxRecDepth 7000 in
set_option maxHeartbeats 650000 in
-- The actual iterated overlap retains both projections and the ordered marks.
/-- A Cartesian recovery describing the original overlap on the total scheme
identifies the given marked transition with the canonical transition. -/
theorem stableMarkedCechTransition_compatible_of_totalProjection
    (e : G ≅ cartesianStableFamily F u)
    (a : cartesianStableFamily G leftLeg ≅ cartesianStableFamily G rightLeg)
    (h : a.hom.iso.hom ≫ pullback.fst sourceProjection rightLeg ≫
        e.hom.iso.hom ≫ pullback.fst recoveredProjection u =
      pullback.fst sourceProjection leftLeg ≫ e.hom.iso.hom ≫
        pullback.fst recoveredProjection u) :
    (cartesianStableFamilyFunctor leftLeg).mapIso e ≪≫ stableMarkedCartesianCechTransition u F =
      a ≪≫ (cartesianStableFamilyFunctor rightLeg).mapIso e := by
  let p := sourceProjection
  let q := recoveredProjection
  let q' := pullback.snd q u
  let e₁ := (cartesianStableFamilyFunctor leftLeg).map e.hom
  let e₂ := (cartesianStableFamilyFunctor rightLeg).map e.hom
  let c := (stableMarkedCartesianCechTransition u F).hom
  have h₁ : e₁.iso.hom ≫ pullback.fst q' leftLeg = pullback.fst p leftLeg ≫ e.hom.iso.hom :=
    MarkedFamilyIso.cartesian_hom_fst e.hom leftLeg _ _
  have h₂ : e₂.iso.hom ≫ pullback.fst q' rightLeg = pullback.fst p rightLeg ≫ e.hom.iso.hom :=
    MarkedFamilyIso.cartesian_hom_fst e.hom rightLeg _ _
  have hc : c.iso.hom ≫ pullback.fst q' rightLeg ≫ pullback.fst q u =
      pullback.fst q' leftLeg ≫ pullback.fst q u := stableMarkedCartesianCechTransition_total u F
  have hcOver : c.iso.hom ≫ pullback.snd q' rightLeg = pullback.snd q' leftLeg := c.hom_over
  have h₁Over : e₁.iso.hom ≫ pullback.snd q' leftLeg = pullback.snd p leftLeg := e₁.hom_over
  have h₂Over : e₂.iso.hom ≫ pullback.snd q' rightLeg = pullback.snd p rightLeg := e₂.hom_over
  have haOver : a.hom.iso.hom ≫ pullback.snd p rightLeg = pullback.snd p leftLeg := a.hom.hom_over
  have h₁Total : e₁.iso.hom ≫ pullback.fst q' leftLeg ≫ pullback.fst q u =
      pullback.fst p leftLeg ≫ e.hom.iso.hom ≫ pullback.fst q u := by
    rw [← Category.assoc e₁.iso.hom, h₁, Category.assoc]
  have h₂Total : e₂.iso.hom ≫ pullback.fst q' rightLeg ≫ pullback.fst q u =
      pullback.fst p rightLeg ≫ e.hom.iso.hom ≫ pullback.fst q u := by
    rw [← Category.assoc e₂.iso.hom, h₂, Category.assoc]
  apply Iso.ext
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  change e₁.iso.hom ≫ c.iso.hom = a.hom.iso.hom ≫ e₂.iso.hom
  apply iteratedCartesianHom_ext q u rightLeg
  · change (e₁.iso.hom ≫ c.iso.hom) ≫ pullback.fst q' rightLeg ≫ pullback.fst q u =
      (a.hom.iso.hom ≫ e₂.iso.hom) ≫ pullback.fst q' rightLeg ≫ pullback.fst q u
    simp only [Category.assoc, hc, h₁Total, h₂Total]
    exact h.symm
  · rw [Category.assoc, hcOver, h₁Over, Category.assoc, h₂Over, haOver]

end WP.AlgebraicGeometry.MarkedCurves
