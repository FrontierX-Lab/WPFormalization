import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedNormalizedComparison
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! Actual lifting into every ordered conic chart on the irreducible locus. -/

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

private def projectiveToStandard (z : T ⟶ U₀) :
    MarkedFamilyIso (pullback.snd (model).prestable.projection
      ((z ≫ toMarkedBase ℂ) ≫ inclusion))
      (pullback.snd axis (z ≫ g₀))
      (cartesianStableFamily model ((z ≫ toMarkedBase ℂ) ≫ inclusion)).prestable.marks
      (baseChangedStandardMark ℂ z) :=
  (chartToLocal (z ≫ toMarkedBase ℂ)).trans
    ⟨baseChangedTrivialization ℂ z, baseChangedTrivialization_ground ℂ z,
      fun i => congrFun (baseChangedTrivialization_marks ℂ z) i⟩

private def relabel {S V W : Scheme.{0}} {f : V ⟶ S} {g : W ⟶ S}
    {s : Fin 4 → (S ⟶ V)} {t : Fin 4 → (S ⟶ W)}
    (e : MarkedFamilyIso f g s t) (π : Equiv.Perm (Fin 4)) :
    MarkedFamilyIso f g (fun i => s (π i)) (fun i => t (π i)) :=
  ⟨e.iso, e.hom_over, fun i => e.marks (π i)⟩

private def reorder_family {S W : Scheme.{0}} (G : StableMarkedCurveFamily S 0 4)
    (π : Equiv.Perm (Fin 4))
    (hs : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks π.toEmbedding G))
    (u : T ⟶ S) {g : W ⟶ T} {t : Fin 4 → (T ⟶ W)}
    (e : MarkedFamilyIso (pullback.snd G.prestable.projection u) g
      (cartesianStableFamily G u).prestable.marks t) :
    MarkedFamilyIso (cartesianStableFamily
      (actualStableSelectedMarks π.toEmbedding G hs) u).prestable.projection g
      (cartesianStableFamily (actualStableSelectedMarks π.toEmbedding G hs) u).prestable.marks
      (fun i => t (π i)) :=
  relabel e π

private def reorder (π : Equiv.Perm (Fin 4)) (z : T ⟶ U₀) :
    MarkedFamilyIso (cartesianStableFamily (chart π)
      ((z ≫ toMarkedBase ℂ) ≫ inclusion)).prestable.projection
      (pullback.snd axis (z ≫ g₀))
      (cartesianStableFamily (chart π) ((z ≫ toMarkedBase ℂ) ≫ inclusion)).prestable.marks
      (fun i => baseChangedStandardMark ℂ z (π i)) :=
  reorder_family model π (chart π).stable ((z ≫ toMarkedBase ℂ) ≫ inclusion)
    (projectiveToStandard z)

/-- Every irreducible family lifts to every ordered affine chart, without
changing its base. The lift lands in the original smooth parameter open. -/
theorem irreducible_lift (p : T ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily T 0 4)
    (hF : ActualMarkedIrreducibleFibres F) (π : Equiv.Perm (Fin 4)) :
    ∃ z : T ⟶ U₀, p = (z ≫ toMarkedBase ℂ) ≫ base ∧
      Nonempty (F ⟶ cartesianStableFamily (affineChart π) (z ≫ toMarkedBase ℂ)) := by
  obtain ⟨z, a, rfl, ha, hm, hx⟩ := normalized_parameter p F hF π
  refine ⟨z, by rw [Category.assoc, smooth_ground], ?_⟩
  let e : F ⟶ cartesianStableFamily (chart π) ((z ≫ toMarkedBase ℂ) ≫ inclusion) :=
    (normalized_iso F π z a ha hm hx).trans (reorder π z).symm
  exact ⟨e ≫ ((cartesianStableFamilyComposition inclusion
    (z ≫ toMarkedBase ℂ)).app (chart π)).inv⟩

variable {S : Scheme.{0}} (p : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S 0 4)
  (π : Equiv.Perm (Fin 4)) {Y : Over (pullback p base)}
  (e : (actualStableChartComparison p base F (affineChart π)).obj.RepresentableBy Y)
local notation "d" => Y.hom ≫ pullback.fst p base

include e in
/-- This lifting property concerns any representative and any test morphism. -/
theorem lift_irreducible (t : T ⟶ S)
    (h : ActualMarkedIrreducibleFibres (cartesianStableFamily F t)) :
    ∃ l : T ⟶ Y.left, l ≫ d = t := by
  obtain ⟨z, hz, ⟨b⟩⟩ := irreducible_lift (t ≫ p) _ h π
  let w := z ≫ toMarkedBase ℂ
  let u : Over.mk (pullback.lift t w hz) ⟶ Y :=
    (e.homEquiv (X := Over.mk (pullback.lift t w hz))).symm
      ((actualStableChartPointEquiv p base F (affineChart π) t w hz).symm b)
  refine ⟨u.left, ?_⟩
  rw [← Category.assoc, Over.w]
  exact pullback.lift_fst _ _ _

end WP.AlgebraicGeometry.MarkedCurves.FourChart
