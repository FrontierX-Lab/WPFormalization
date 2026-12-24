import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothFourMarkedParameterDetection
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! Transport the complete ordered comparison back to the local marked conic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry WP.Geometry.ThreePatchBase WP.AlgebraicGeometry.MarkedCurves
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.SmoothBaseP1

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart

local notation "model" => globalFourMarkedStableFamily ℂ
local notation "axis" => lineStructureMorphism ℂ
local notation "inclusion" => openPatch ℂ 0
local notation "base" => inclusion ≫ axis
local notation "R₀" => BaseRing ℂ
local notation "ρ₀" => parameterMap ℂ
local notation "U₀" => Spec (CommRingCat.of R₀)
local notation "g₀" => RelativeP1.basePoint ℂ R₀ ρ₀
local notation "a₀" => Spec.map (CommRingCat.ofHom ρ₀)

variable {T : Scheme.{0}}

open GlobalFourMarked

private theorem local_chart_square (z : T ⟶ Patch ℂ) : IsPullback
    (familyToOriginal ℂ z ≫ localInclusion ℂ 0) (familyProjection ℂ z)
    (projection ℂ) (z ≫ inclusion) :=
  (IsPullback.of_hasPullback _ _).paste_horiz (local_isPullback ℂ 0).flip

/-- The actual marked family over the projective chart restricts, with unchanged
labels, to the local smoothing family, over arbitrary schemes. -/
def chartToLocal (z : T ⟶ Patch ℂ) :
    MarkedFamilyIso (pullback.snd (model).prestable.projection (z ≫ inclusion))
      (familyProjection ℂ z) (cartesianStableFamily model (z ≫ inclusion)).prestable.marks
      (familyMark ℂ z) := by
  let h := local_chart_square z
  refine ⟨h.isoPullback.symm, h.isoPullback_inv_snd, ?_⟩
  intro i
  change cartesianMarks _ _ _ (model).prestable.section_eq i ≫ h.isoPullback.inv = _
  apply pullback.hom_ext
  · apply (cancel_mono (localInclusion ℂ 0)).mp
    change (_ ≫ h.isoPullback.inv) ≫ familyToOriginal ℂ z ≫ localInclusion ℂ 0 =
      (familyMark ℂ z i ≫ familyToOriginal ℂ z) ≫ localInclusion ℂ 0
    rw [Category.assoc, h.isoPullback_inv_fst, familyMark_toOriginal, Category.assoc]
    exact (cartesianMarks_fst _ _ _ (model).prestable.section_eq i).trans
      ((Category.assoc _ _ _).trans (congrArg (fun j => z ≫ j) (sectionMap_original ℂ 0 i)))
  change (_ ≫ h.isoPullback.inv) ≫ familyProjection ℂ z = familyMark ℂ z i ≫ familyProjection ℂ z
  rw [Category.assoc, h.isoPullback_inv_snd, familyMark_section]
  exact cartesianMarks_snd _ _ _ (model).prestable.section_eq i

private def forget_label {T X Y : Scheme.{0}} {f : X ⟶ T} {g : Y ⟶ T}
    (s : Fin 4 → (T ⟶ X)) (t : Fin 4 → (T ⟶ Y)) (π : Equiv.Perm (Fin 4))
    (d : MarkedFamilyIso f g (fun i => s (π i)) (fun i => t (π i))) :
    MarkedFamilyIso f g s t :=
  ⟨d.iso, d.hom_over, fun i => by
    obtain ⟨j, rfl⟩ := π.surjective i
    exact d.marks j⟩

private def conic_comparison {T V W : Scheme.{0}} (G : StableMarkedCurveFamily T 0 4)
    (π : Equiv.Perm (Fin 4))
    (hs : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks π.toEmbedding G))
    (l : V ⟶ T) (a b : W ⟶ V)
    (f : cartesianStableFamily (cartesianStableFamily
      (actualStableSelectedMarks π.toEmbedding G hs) l) a ⟶
      cartesianStableFamily (cartesianStableFamily
        (actualStableSelectedMarks π.toEmbedding G hs) l) b) :
    cartesianStableFamily G (a ≫ l) ⟶ cartesianStableFamily G (b ≫ l) := by
  let H := actualStableSelectedMarks π.toEmbedding G hs
  let d := (cartesianStableFamilyComposition l a).app H
  let e := (cartesianStableFamilyComposition l b).app H
  let k : cartesianStableFamily H (a ≫ l) ⟶ cartesianStableFamily H (b ≫ l) :=
    d.inv ≫ f ≫ e.hom
  exact forget_label (f := pullback.snd G.prestable.projection (a ≫ l))
    (g := pullback.snd G.prestable.projection (b ≫ l))
    (cartesianStableFamily G (a ≫ l)).prestable.marks
    (cartesianStableFamily G (b ≫ l)).prestable.marks π k

/-- Any comparison over an arbitrary test induces a marked isomorphism of the
original local smoothing families. -/
def localComparison (π : Equiv.Perm (Fin 4)) (a b : T ⟶ Patch ℂ)
    (f : cartesianStableFamily (affineChart π) a ⟶ cartesianStableFamily (affineChart π) b) :
    MarkedFamilyIso (familyProjection ℂ a) (familyProjection ℂ b)
      (familyMark ℂ a) (familyMark ℂ b) :=
  ((chartToLocal a).symm.trans
    (conic_comparison model π (chart π).stable inclusion a b f)).trans (chartToLocal b)

private def baseChange (u : T ⟶ U₀) :
    MarkedFamilyIso (familyProjection ℂ (u ≫ toMarkedBase ℂ)) (pullback.snd axis (u ≫ g₀))
      (familyMark ℂ (u ≫ toMarkedBase ℂ)) (baseChangedStandardMark ℂ u) :=
  ⟨baseChangedTrivialization ℂ u, baseChangedTrivialization_ground ℂ u,
    fun i => congrFun (baseChangedTrivialization_marks ℂ u) i⟩

/-- On the full smooth open the affine chart has unique parameters on all schemes. -/
theorem smooth_patch_unique (π : Equiv.Perm (Fin 4)) (u v : T ⟶ U₀)
    (h : (u ≫ toMarkedBase ℂ) ≫ base = (v ≫ toMarkedBase ℂ) ≫ base)
    (f : cartesianStableFamily (affineChart π) (u ≫ toMarkedBase ℂ) ⟶
      cartesianStableFamily (affineChart π) (v ≫ toMarkedBase ℂ)) : u = v := by
  rw [Category.assoc, Category.assoc, smooth_ground] at h
  exact smooth_parameter_injective u v h
    (((baseChange u).symm.trans (localComparison π _ _ f)).trans (baseChange v))

end WP.AlgebraicGeometry.MarkedCurves.FourChart
