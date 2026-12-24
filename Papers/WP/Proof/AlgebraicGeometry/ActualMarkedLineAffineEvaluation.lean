import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedLineSectionNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualGlobalUnitSectionPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedLineIsoTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedLineSectionRatios

/-! Evaluation in the true affine marked denominator frame is linear on
the original global section module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.GroundSections
open WP.Geometry.ModuleHomSheaf.UnitPullback
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} {M : X.Modules}
  (q : X ⟶ Spec (CommRingCat.of R)) (s : Spec (CommRingCat.of R) ⟶ X) (hs : s ≫ q = 𝟙 _)
  (t₀ : unit X ⟶ M) [IsIso (actualMarkedLinePullSection s t₀)]

private abbrev S := Spec (CommRingCat.of R)
private abbrev G := (affineGroundModuleSheafFunctor q).obj M
private abbrev Z := (affineGroundModuleSheafFunctor (𝟙 (S (R := R)))).obj (unit (S (R := R)))
private abbrev tInv := inv (actualMarkedLinePullSection s t₀)

include hs in
private theorem hGround : s ≫ q = (𝟙 (S (R := R))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R R)) := by
  rw [hs]
  change 𝟙 _ = 𝟙 _ ≫ Spec.map (𝟙 (CommRingCat.of R))
  simp

private theorem specConstant_top (a : R) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom
      (affineGroundConstants (𝟙 (S (R := R))) ⊤ a) = a := by
  have hh : affineGroundConstants (𝟙 (S (R := R))) ⊤ =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv := by
    let f : S (R := R) ⟶ S (R := R) := 𝟙 _
    have he := f.appLE_eq_app (U := ⊤)
    exact (congrArg ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ ·) he).trans
      (by simp [f])
  rw [hh]
  exact (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.apply_symm_apply a

set_option maxHeartbeats 1250000 in
-- The semilinear map is the actual adjunction at the original affine section.
/-- Evaluation in the genuine affine mark frame is linear over the actual
original affine base ring. -/
def actualMarkedLineAffineEvaluation : (G q (M := M)).obj.obj (op ⊤) →ₗ[R] R where
  toFun x := (Scheme.ΓSpecIso (CommRingCat.of R)).hom
    (actualGroundPullbackSection q (𝟙 (S (R := R))) s (hGround q s hs)
      M (unit (S (R := R))) (tInv s t₀) ⊤ x)
  map_add' x y := by
    rw [map_add, map_add]
  map_smul' a x := by
    let u := actualGroundPullbackSection q (𝟙 (S (R := R))) s (hGround q s hs)
      M (unit (S (R := R))) (tInv s t₀) ⊤
    let I := (Scheme.ΓSpecIso (CommRingCat.of R)).hom
    change I (u (a • x)) = a * I (u x)
    rw [map_smulₛₗ]
    change I ((a : R) • (show (Z (R := R)).obj.obj (op ⊤) from u x)) = _
    rw [affineGroundModuleSheafFunctor_smul]
    change I (affineGroundConstants (𝟙 (S (R := R))) ⊤ a * (show Γ(S, ⊤) from u x)) = _
    rw [map_mul, specConstant_top]

/-- The linear evaluation on actual global sections is the original
ratio definition on the corresponding actual unit-source morphism. -/
theorem actualMarkedLineAffineEvaluation_ratio (t : unit X ⟶ M) :
    actualMarkedLineAffineEvaluation q s hs t₀ (actualGlobalUnitSectionEquiv M t) =
      actualMarkedLineRatio t₀ s t := by
  unfold actualMarkedLineAffineEvaluation actualMarkedLineRatio
  change _ = (Scheme.ΓSpecIso (CommRingCat.of R)).hom
    (actualGlobalUnitSectionEquiv (unit (S (R := R)))
      (actualMarkedLinePullSection s t ≫ tInv s t₀))
  rw [show actualMarkedLinePullSection s t ≫ tInv s t₀ =
    (unitPullbackIso s).inv ≫ (Scheme.Modules.pullback s).map t ≫ tInv s t₀ from
    Category.assoc _ _ _]
  rw [actualGlobalUnitSectionEquiv_pullback q (𝟙 _) s (hGround q s hs)]
  rfl

section BaseChange

variable {K : Type} [CommRing K] [Algebra R K] {Y : Scheme.{0}}
private abbrev r := Spec.map (CommRingCat.ofHom (algebraMap R K))

private theorem ratioCoefficient_congr {B : Scheme.{0}} {g h : B ⟶ X} (w : g = h)
    (a b : unit X ⟶ M) [IsIso (actualMarkedLinePullSection g a)]
    [IsIso (actualMarkedLinePullSection h a)] :
    unitCoefficient
      (actualMarkedLinePullSection g b ≫ inv (actualMarkedLinePullSection g a)) =
      unitCoefficient
        (actualMarkedLinePullSection h b ≫ inv (actualMarkedLinePullSection h a)) := by
  subst h
  rfl

set_option maxHeartbeats 1300000 in
-- Comparison retains the exact pullbacks of both original frames and the given section.
/-- Marked ratios commute with arbitrary affine scalar extension of the
actual denominator and numerator sections. -/
theorem actualMarkedLineRatio_affineBaseChange
    (σ : Spec (CommRingCat.of R) ⟶ X) (τ : Spec (CommRingCat.of K) ⟶ Y) (f : Y ⟶ X)
    (w : τ ≫ f = r (R := R) (K := K) ≫ σ) {N : Y.Modules}
    (e : (Scheme.Modules.pullback f).obj M ≅ N) (a b : unit X ⟶ M) (c d : unit Y ⟶ N)
    (ha : actualMarkedLinePullSection f a ≫ e.hom = c)
    (hb : actualMarkedLinePullSection f b ≫ e.hom = d)
    [IsIso (actualMarkedLinePullSection σ a)] [IsIso (actualMarkedLinePullSection τ c)] :
    actualMarkedLineRatio c τ d = algebraMap R K (actualMarkedLineRatio a σ b) := by
  let : IsIso (actualMarkedLinePullSection (τ ≫ f) a) :=
    (actualMarkedLinePullSection_isIso_of_transport_iff f τ e a c ha).mp inferInstance
  let : IsIso (actualMarkedLinePullSection (r (R := R) (K := K) ≫ σ) a) :=
    w ▸ inferInstanceAs (IsIso (actualMarkedLinePullSection (τ ≫ f) a))
  have hh := actualMarkedLinePullSection_ratio_eq_of_transport f τ e a b c d ha hb
  have hRaw := (hh.trans (ratioCoefficient_congr (M := M) w a b)).trans
    (actualMarkedLinePullSection_ratio_comp σ (r (R := R) (K := K)) a b)
  unfold actualMarkedLineRatio
  rw [hRaw]
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R K))) _

set_option maxHeartbeats 1550000 in
-- Compare the actual adjunction on global sections, then the original marked ratio.
/-- The linear marked evaluation commutes with the actual pullback of
whole original global sections along arbitrary affine scalar extension. -/
theorem actualMarkedLineAffineEvaluation_baseChange
    (p : Y ⟶ Spec (CommRingCat.of K)) (f : Y ⟶ X)
    (h : f ≫ q = p ≫ r (R := R) (K := K))
    (τ : Spec (CommRingCat.of K) ⟶ Y) (hτ : τ ≫ p = 𝟙 _)
    (w : τ ≫ f = r (R := R) (K := K) ≫ s) {N : Y.Modules}
    (e : (Scheme.Modules.pullback f).obj M ≅ N) (u₀ : unit Y ⟶ N)
    (hu₀ : actualMarkedLinePullSection f t₀ ≫ e.hom = u₀)
    [IsIso (actualMarkedLinePullSection τ u₀)] (x : (G q (M := M)).obj.obj (op ⊤)) :
    actualMarkedLineAffineEvaluation p τ hτ u₀
        (actualGroundPullbackSection q p f h M N e.hom ⊤ x) =
      algebraMap R K (actualMarkedLineAffineEvaluation q s hs t₀ x) := by
  let t := (actualGlobalUnitSectionEquiv M).symm x
  have ht : actualGlobalUnitSectionEquiv M t = x := Equiv.apply_symm_apply _ _
  let u := actualMarkedLinePullSection f t ≫ e.hom
  have hu : actualGlobalUnitSectionEquiv N u =
      actualGroundPullbackSection q p f h M N e.hom ⊤ x := by
    have h' : u = (unitPullbackIso f).inv ≫ (Scheme.Modules.pullback f).map t ≫ e.hom :=
      Category.assoc _ _ _
    rw [h', actualGlobalUnitSectionEquiv_pullback q p f h M N e.hom, ht]
  rw [← hu, actualMarkedLineAffineEvaluation_ratio, ← ht,
    actualMarkedLineAffineEvaluation_ratio]
  exact actualMarkedLineRatio_affineBaseChange s τ f w e t₀ t u₀ u hu₀ rfl

end BaseChange

end WP.AlgebraicGeometry.MarkedCurves
