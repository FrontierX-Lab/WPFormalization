import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedUnitTest
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! Express the remaining local test using one conic family, independent of labels. -/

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

local notation "X" => (Polynomial.X : Polynomial ℂ)
variable {A K : Type} [CommRing A] [Field K]

/-- Change all four labels of an arbitrary stable family. -/
def permute (F : StableMarkedCurveFamily T 0 4) (π : Equiv.Perm (Fin 4)) :
    StableMarkedCurveFamily T 0 4 := by
  refine actualStableSelectedMarks π.toEmbedding F ?_
  intro L _ _ y
  let p := pullback.snd F.prestable.projection y
  let t := fibreMarks F.prestable y
  let s := fibreMarks (actualPrestableSelectedMarks π.toEmbedding F) y
  let j : MarkedFamilyIso p p s s → MarkedFamilyIso p p t t := fun a =>
    ⟨a.iso, a.hom_over, fun i => by
      obtain ⟨l, rfl⟩ := π.surjective i
      exact a.marks l⟩
  have : Finite (MarkedFamilyIso p p t t) := F.stable L y
  exact Finite.of_injective j (fun _ _ he => MarkedFamilyIso.ext_iso (congrArg
    (fun a : MarkedFamilyIso p p t t => a.iso) he))

private def inv_labels {S V : Scheme.{0}} {f : S ⟶ T} {g : V ⟶ T}
    (s : Fin 4 → (T ⟶ S)) (t : Fin 4 → (T ⟶ V)) (π : Equiv.Perm (Fin 4))
    (e : MarkedFamilyIso f g s (fun i => t (π i))) :
    MarkedFamilyIso f g (fun i => s (π.symm i)) t :=
  ⟨e.iso, e.hom_over, fun i => (e.marks (π.symm i)).trans (congrArg t (π.apply_symm_apply i))⟩

private def move_labels {S V : Scheme.{0}} (F : StableMarkedCurveFamily S 0 4)
    (G : StableMarkedCurveFamily V 0 4) (π : Equiv.Perm (Fin 4))
    (hs : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks π.toEmbedding G))
    (t : T ⟶ S) (z : T ⟶ V) (e : cartesianStableFamily F t ⟶
      cartesianStableFamily (actualStableSelectedMarks π.toEmbedding G hs) z) :
    cartesianStableFamily (permute F π.symm) t ⟶ cartesianStableFamily G z :=
  inv_labels (f := pullback.snd F.prestable.projection t)
    (g := pullback.snd G.prestable.projection z)
    (cartesianStableFamily F t).prestable.marks (cartesianStableFamily G z).prestable.marks π e

private def restore_labels {V : Scheme.{0}} (F : StableMarkedCurveFamily T 0 4)
    (G : StableMarkedCurveFamily V 0 4) (π : Equiv.Perm (Fin 4))
    (hs : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks π.toEmbedding G))
    (z : T ⟶ V) (e : permute F π.symm ⟶ cartesianStableFamily G z) :
    F ⟶ cartesianStableFamily (actualStableSelectedMarks π.toEmbedding G hs) z := by
  refine ⟨e.iso, e.hom_over, ?_⟩
  intro i
  have he : F.prestable.marks (π.symm (π i)) ≫ e.iso.hom =
      (cartesianStableFamily G z).prestable.marks (π i) := e.marks (π i)
  rw [π.symm_apply_apply] at he
  exact he

/-- Read the comparison directly as an isomorphism to the local smoothing. -/
def to_conic {S : Scheme.{0}} (F : StableMarkedCurveFamily S 0 4) (π : Equiv.Perm (Fin 4))
    (t : T ⟶ S) (z : T ⟶ Patch ℂ)
    (e : cartesianStableFamily F t ⟶ cartesianStableFamily (affineChart π) z) :
    MarkedFamilyIso (cartesianStableFamily (permute F π.symm) t).prestable.projection
      (familyProjection ℂ z) (cartesianStableFamily (permute F π.symm) t).prestable.marks
      (familyMark ℂ z) :=
  (move_labels F model π (chart π).stable t (z ≫ inclusion)
    (e ≫ ((cartesianStableFamilyComposition inclusion z).app (chart π)).hom)).trans
      (chartToLocal z)

/-- Recover the ordered chart comparison with no change of base. -/
def from_conic (F : StableMarkedCurveFamily T 0 4) (π : Equiv.Perm (Fin 4))
    (z : T ⟶ Patch ℂ)
    (e : MarkedFamilyIso (permute F π.symm).prestable.projection (familyProjection ℂ z)
      (permute F π.symm).prestable.marks (familyMark ℂ z)) :
    F ⟶ cartesianStableFamily (affineChart π) z :=
  restore_labels F model π (chart π).stable (z ≫ inclusion) (e.trans (chartToLocal z).symm)
    ≫ ((cartesianStableFamilyComposition inclusion z).app (chart π)).inv

end WP.AlgebraicGeometry.MarkedCurves.FourChart
