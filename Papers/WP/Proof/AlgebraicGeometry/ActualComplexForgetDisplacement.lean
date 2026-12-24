import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetVanishes

/-! The derivative detects the entire collision subscheme of the modified stable family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)

open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

attribute [local instance] PointedPrestableFamily.proper

variable {R : Type} [CommRing R] [Algebra ℂ R]
    {E : StableMarkedCurveFamily (aff R) g n} {t : Fin n}
    {a : aff R ⟶ E.prestable.curve} (L : Collision E t a)

omit [Algebra ℂ R] in
theorem axis_iso {S : Scheme.{0}} [IsLocallyNoetherian S] (p : S ⟶ aff R)
    [IsSeparated p] (s : aff R ⟶ S) (hs : s ≫ p = 𝟙 _)
    (u : S ⟶ aff (Polynomial R)) [Etale u] (hu : s ≫ u = value (0 : R))
    (he : u ≫ axis R = p) :
    IsIso (conormalMap (value (0 : R)) s u (𝟙 _) (hu.trans (Category.id_comp _).symm)) := by
  let _ : IsClosedImmersion (s ≫ p) := hs.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 _))
  let _ : IsClosedImmersion s := IsClosedImmersion.of_comp _ p
  let _ : IsClosedImmersion (value (0 : R) ≫ axis R) := by rw [value_base]; infer_instance
  let _ : IsClosedImmersion (value (0 : R)) := IsClosedImmersion.of_comp _ (axis R)
  exact actualEtaleMarkedConormal_map_isIso (axis R) p _ _ u (value_base _) hs hu he

theorem displacement [IsLocallyNoetherian (aff R)] {T : Scheme.{0}} (x : T ⟶ aff R)
    (h : Vanishes x (L.old t)) : x ≫ a = x ≫ E.prestable.marks t := by
  obtain ⟨z,hz,hz'⟩ := L.zero
  let _ := L.D.proper L.F.cover
  let p := E.prestable.projection
  let q := L.D.down ≫ p
  let _ := LocallyOfFiniteType.isLocallyNoetherian p
  let _ := LocallyOfFiniteType.isLocallyNoetherian q
  let _ := isLocallyNoetherian_of_isOpenImmersion L.F.inc
  let _ := isLocallyNoetherian_of_isOpenImmersion (L.F.tail L.d L.D)
  have hq : L.w t.castSucc ≫ q = 𝟙 _ := by
    rw [show q = _ from rfl,← Category.assoc,L.old]
    exact E.prestable.section_eq t
  have hw : Vanishes x (zero_source L z hz') := by
    exact (same_base x (zero_source L z hz') (L.old t) L.F.inc (L.F.tail L.d L.D)
      L.F.fac hz (source_inc L)
      (open_iso _ (E.prestable.section_eq t) L.F.inc _ L.F.fac)
      (open_iso _ hq _ _ hz)).mpr h
  have hh : value (0 : R) ≫ scaleMap L.d = value 0 :=
    (scale_zero L.d).trans (Category.id_comp _)
  have h₁ := axis_iso (L.F.inc ≫ p) L.F.lift (by
    rw [← Category.assoc,L.F.fac]; exact E.prestable.section_eq t) L.F.coord L.F.zero L.F.base
  have h₂ := axis_iso (L.F.tail L.d L.D ≫ q) z
    (by rw [← Category.assoc,hz,hq]) (L.F.tailCoord L.d) hz' (L.F.tail_base L.d L.D)
  have hv := (same_base x (zero_source L z hz') hh L.F.coord (L.F.tailCoord L.d)
    L.F.zero hz' (source_coord L) h₁ h₂).mp hw
  exact coincide_of_value L x (scale_test L.d x hv)

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
