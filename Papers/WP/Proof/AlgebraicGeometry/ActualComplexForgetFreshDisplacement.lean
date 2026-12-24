import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshScale
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetVerticalNatural

/-! Vanishing at the fresh mark detects coincidence. -/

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
theorem axis_value_iso {S : Scheme.{0}} [IsLocallyNoetherian S] (p : S ⟶ aff R)
    [IsSeparated p] (s : aff R ⟶ S) (hs : s ≫ p = 𝟙 _)
    (u : S ⟶ aff (Polynomial R)) [Etale u] (y : R) (hu : s ≫ u = value y)
    (he : u ≫ axis R = p) :
    IsIso (conormalMap (value y) s u (𝟙 _) (hu.trans (Category.id_comp _).symm)) := by
  let _ : IsClosedImmersion (s ≫ p) := hs.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 _))
  let _ : IsClosedImmersion s := IsClosedImmersion.of_comp _ p
  let _ : IsClosedImmersion (value y ≫ axis R) := by rw [value_base]; infer_instance
  let _ : IsClosedImmersion (value y) := IsClosedImmersion.of_comp _ (axis R)
  exact actualEtaleMarkedConormal_map_isIso (axis R) p _ _ u (value_base _) hs hu he

theorem fresh_displacement [IsLocallyNoetherian (aff R)] {T : Scheme.{0}}
    (ha : a ≫ E.prestable.projection = 𝟙 _) (x : T ⟶ aff R)
    (h : Vanishes x L.last) : x ≫ a = x ≫ E.prestable.marks t := by
  obtain ⟨z,hz,hz'⟩ := L.one
  let _ := L.D.proper L.F.cover
  let p := E.prestable.projection
  let q := L.D.down ≫ p
  let _ := LocallyOfFiniteType.isLocallyNoetherian p
  let _ := LocallyOfFiniteType.isLocallyNoetherian q
  let _ := isLocallyNoetherian_of_isOpenImmersion L.F.inc
  let _ := isLocallyNoetherian_of_isOpenImmersion (L.F.tail L.d L.D)
  have hq : L.w (Fin.last n) ≫ q = 𝟙 _ := by
    rw [show q = _ from rfl,← Category.assoc,L.last]
    exact ha
  let u := z ≫ source L
  have hu : u ≫ L.F.inc = a := by
    rw [show u = _ from rfl,Category.assoc,source_inc L,← Category.assoc,hz,L.last]
  have hw : Vanishes x (show z ≫ source L = u from rfl) := by
    exact (same_base x (show z ≫ source L = u from rfl) L.last L.F.inc (L.F.tail L.d L.D)
      hu hz (source_inc L) (open_iso _ ha L.F.inc _ hu) (open_iso _ hq _ _ hz)).mpr h
  have hh : value (1 : R) ≫ scaleMap L.d = value L.d := by rw [scaleMap,scale,mul_one]
  have hv : u ≫ L.F.coord = value L.d := by
    rw [show u = _ from rfl,Category.assoc,source_coord L,← Category.assoc,hz',hh]
  have h₁ := axis_value_iso (L.F.inc ≫ p) u
    (by rw [← Category.assoc,hu]; exact ha) L.F.coord L.d hv L.F.base
  have h₂ := axis_value_iso (L.F.tail L.d L.D ≫ q) z
    (by rw [← Category.assoc,hz,hq]) (L.F.tailCoord L.d) 1 hz' (L.F.tail_base L.d L.D)
  have he := (same_base x (show z ≫ source L = u from rfl) hh L.F.coord (L.F.tailCoord L.d)
    hv hz' (source_coord L) h₁ h₂).mp hw
  exact coincide_of_value L x (translated_test L.d x hh he)

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
