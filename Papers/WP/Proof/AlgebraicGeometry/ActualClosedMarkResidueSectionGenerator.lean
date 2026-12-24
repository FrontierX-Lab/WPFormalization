import Papers.WP.Proof.AlgebraicGeometry.ActualLocalLineResidueGenerator
import Papers.WP.Proof.AlgebraicGeometry.ActualUnitSectionGeneratorCover

/-! A generating marker value in the actual closed fibre gives a generator
at the original mark over its affine local base. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "pull" => actualMarkedLinePullSection

variable {R : Type} [CommRing R] [IsLocalRing R]
private abbrev k := IsLocalRing.ResidueField R
private abbrev S := Spec (CommRingCat.of R)
private abbrev T := Spec (CommRingCat.of (k (R := R)))
private abbrev r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))

set_option maxHeartbeats 1000000 in
-- Both pullback paths retain the original line and the exact whole section morphism.
/-- If the restriction of the genuine line is framed over the local affine
base and its original section generates at the corresponding residue mark,
its value at the original mark is an actual generator. -/
theorem actualClosedMarkSection_isIso_of_residueGenerator
    {X Y : Scheme.{0}} (σ : S (R := R) ⟶ X) (τ : T (R := R) ⟶ Y) (f : Y ⟶ X)
    (h : τ ≫ f = r (R := R) ≫ σ) {M : X.Modules} {N : Y.Modules}
    (e : (Scheme.Modules.pullback f).obj M ≅ N)
    (t : unit X ⟶ M) (u : unit Y ⟶ N) (hu : pull f t ≫ e.hom = u)
    (a : (Scheme.Modules.pullback σ).obj M ≅ unit (S (R := R)))
    [IsIso (pull τ u)] : IsIso (pull σ t) := by
  let P := Scheme.Modules.pullback τ
  have hComp : IsIso (pull τ (pull f t) ≫ P.map e.hom) := by
    change IsIso ((WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso τ).inv ≫
      P.map (pull f t) ≫ P.map e.hom)
    rw [← P.map_comp, hu]
    change IsIso (pull τ u)
    infer_instance
  have hPull : IsIso (pull τ (pull f t)) :=
    IsIso.of_isIso_comp_right (pull τ (pull f t)) (P.map e.hom)
  have hResidue : IsIso (pull (r (R := R) ≫ σ) t) := by
    rw [← h]
    exact (actualMarkedLinePullSection_isIso_comp_iff f τ t).mp hPull
  let : IsIso (pull (r (R := R)) (pull σ t)) :=
    (actualMarkedLinePullSection_isIso_comp_iff σ (r (R := R)) t).mpr hResidue
  exact actualLocalFramedUnitSection_isIso_of_residueGenerator a (pull σ t)

/-- The genuine third-mark Cartier line automatically supplies the frame
needed for the actual residue-to-mark generator comparison. -/
theorem actualClosedMarkDivisorSection_isIso_of_residueGenerator
    {B : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily B g n) (i : Fin n)
    (σ : S (R := R) ⟶ F.prestable.curve) {Y : Scheme.{0}} (τ : T (R := R) ⟶ Y)
    (f : Y ⟶ F.prestable.curve) (h : τ ≫ f = r (R := R) ≫ σ)
    {N : Y.Modules} (e : (Scheme.Modules.pullback f).obj (actualSingleMarkDivisorLine F i) ≅ N)
    (t : unit F.prestable.curve ⟶ actualSingleMarkDivisorLine F i)
    (u : unit Y ⟶ N) (hu : pull f t ≫ e.hom = u) [IsIso (pull τ u)] : IsIso (pull σ t) := by
  let a := (actualLocalSingleMarkDivisorLine_pullback_hasFrame F i σ).some
  exact actualClosedMarkSection_isIso_of_residueGenerator σ τ f h e t u hu a

end WP.AlgebraicGeometry.MarkedCurves
