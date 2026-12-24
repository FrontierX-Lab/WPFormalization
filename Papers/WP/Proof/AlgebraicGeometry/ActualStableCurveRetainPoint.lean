import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyOverForgetPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveWithSection

/-! Retain the image of the point in the universal curve and recover
morphisms when the original curve is unchanged. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev S := Spec (CommRingCat.of ℂ)
private abbrev M (g : ℕ) := StableMarkedFamilyOver S g 1

variable {g : ℕ} (h : 2 < 2 * g)

/-- Forget the sole mark and keep its actual image as a section,
allowing it to pass through a node in the stabilized family. -/
def retainPoint : M g ⥤ StableCurveWithSection S g where
  obj F := ⟨(forgetPoint h).obj F, (forgetImage h).app F, forgetImage_section h F⟩
  map a := ⟨(forgetPoint h).map a, ((forgetImage h).naturality a).symm⟩
  map_id F := Subtype.ext ((forgetPoint h).map_id F)
  map_comp a b := Subtype.ext ((forgetPoint h).map_comp a b)

private abbrev c (F : M g) := (forgetContraction h).app F
private abbrev p (F : M g) := F.family.prestable.projection
private abbrev q (F : M g) := ((forgetPoint h).obj F).family.prestable.projection

variable {F G : M g}

private theorem over_eq (X : M g) : c h X ≫ q h X = p X :=
  actualForgetOnlyMarkCanonicalAffineGluedComparison_over X.ground X.family h

private theorem square_eq (a : F ⟶ G) :
    a.totalMap ≫ c h G = c h F ≫ ((retainPoint h).map a).val.totalMap :=
  (forgetContraction h).naturality a

/-- The comparison on the target alone suffices to recover equality of arrows. -/
theorem retainPoint_injective (hG : IsIso (c h G)) :
    Function.Injective (fun a : F ⟶ G => (retainPoint h).map a) := by
  intro a b he
  apply Arrow.ext
  · exact congrArg (fun v => v.val.baseMap) he
  · apply (cancel_mono (c h G)).mp
    change (retainPoint h).map a = (retainPoint h).map b at he
    rw [square_eq, square_eq, he]

set_option maxRecDepth 4600 in
set_option maxHeartbeats 4400000 in
-- Pasting with the original contraction identifies the Cartesian comparison.
/-- On families unchanged by contraction, the pointed stable curve and its
image section recover every Cartesian arrow without a choice of coordinates. -/
theorem retainPoint_bijective (hF : IsIso (c h F)) (hG : IsIso (c h G)) :
    Function.Bijective (fun a : F ⟶ G => (retainPoint h).map a) := by
  refine ⟨retainPoint_injective h hG, ?_⟩
  intro a
  let u : F.base ⟶ G.base := a.val.baseMap
  let v := a.val.totalMap
  let z := c h F ≫ v ≫ inv (c h G)
  have he : z ≫ c h G = c h F ≫ v := by simp [z]
  have hv : IsPullback v (q h F) (q h G) u := a.val.square
  have hz : z ≫ p G = p F ≫ u := by
    rw [← over_eq h G, ← Category.assoc, he, Category.assoc, hv.w,
      ← Category.assoc, over_eq]
  have isoSquare (X : M g) (hi : IsIso (c h X)) : IsPullback (c h X) (p X) (q h X) (𝟙 X.base) := by
    exact IsPullback.of_horiz_isIso ⟨(over_eq h X).trans (Category.comp_id _).symm⟩
  have hp : IsPullback z (p F) (p G) u := by
    have big : IsPullback (z ≫ c h G) (p F) (q h G) (u ≫ 𝟙 _) := by
      rw [he, Category.comp_id]
      simpa only [Category.id_comp] using (isoSquare F hF).paste_horiz hv
    exact big.of_right hz (isoSquare G hG)
  have hm (i : Fin 1) : F.family.prestable.marks i ≫ z = u ≫ G.family.prestable.marks i := by
    rw [Subsingleton.elim i 0]
    apply (cancel_mono (c h G)).mp
    rw [Category.assoc, he, ← Category.assoc, Category.assoc u]
    exact a.property
  let b : F ⟶ G := ⟨u, z, a.val.ground_eq, hp, hm⟩
  refine ⟨b, Subtype.ext (Arrow.ext rfl ?_)⟩
  apply (cancel_epi (c h F)).mp
  exact (square_eq h b).symm.trans he

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
