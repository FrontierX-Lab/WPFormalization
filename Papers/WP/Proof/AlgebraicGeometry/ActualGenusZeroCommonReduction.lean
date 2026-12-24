import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedLocalComparison
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! A comparison over a thickened test restricts to the identity over the common base. -/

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

section Restrict

variable {U V : Scheme.{0}} {n : ℕ} (F : StableMarkedCurveFamily U 0 n)

private def toCommon (a : T ⟶ U) (t : V ⟶ T) (u : V ⟶ U) (h : t ≫ a = u) :
    cartesianStableFamily (cartesianStableFamily F a) t ⟶ cartesianStableFamily F u :=
  ((cartesianStableFamilyComposition a t).app F).hom ≫
    eqToHom (congrArg (cartesianStableFamily F) h)

private theorem toCommon_fst (a : T ⟶ U) (t : V ⟶ T) (u : V ⟶ U) (h : t ≫ a = u) :
    (toCommon F a t u h).iso.hom ≫ pullback.fst F.prestable.projection u =
      pullback.fst (pullback.snd F.prestable.projection a) t ≫
        pullback.fst F.prestable.projection a := by
  subst u
  change ((iteratedPullbackIso F.prestable.projection a t).hom ≫ 𝟙 _) ≫ _ = _
  rw [Category.comp_id, iteratedPullbackIso_fst]

/-- If the parameters coincide after restriction, the underlying automorphism
must be the identity there, including on nonreduced tests. -/
theorem reduction_identity (p : V ⟶ Spec (CommRingCat.of ℂ)) (hn : 3 ≤ n)
    (a b : T ⟶ U) (t : V ⟶ T) (h : t ≫ a = t ≫ b)
    (e : cartesianStableFamily F a ⟶ cartesianStableFamily F b)
    (u : V ⟶ pullback F.prestable.projection a)
    (hu : u ≫ pullback.snd F.prestable.projection a = t) :
    u ≫ e.iso.hom ≫ pullback.fst F.prestable.projection b =
      u ≫ pullback.fst F.prestable.projection a := by
  let q := F.prestable.projection
  let A := cartesianStableFamily F a
  let B := cartesianStableFamily F b
  let v := pullback.lift u (𝟙 V) (show u ≫ pullback.snd q a = 𝟙 _ ≫ t by
    rw [Category.id_comp]; exact hu)
  have hv : v ≫ pullback.fst (pullback.snd q a) t = u := pullback.lift_fst _ _ _
  let f := (cartesianStableFamilyFunctor t).map e
  have hf : f.iso.hom ≫ pullback.fst (pullback.snd q b) t =
      pullback.fst (pullback.snd q a) t ≫ e.iso.hom :=
    e.cartesian_hom_fst t A.prestable.section_eq B.prestable.section_eq
  have he : f ≫ toCommon F b t (t ≫ b) rfl = toCommon F a t (t ≫ b) h :=
    (actualStableGenusZero_subsingleton (cartesianStableFamily A t)
      (cartesianStableFamily F (t ≫ b)) p hn).elim _ _
  have he' : f.iso.hom ≫ (toCommon F b t (t ≫ b) rfl).iso.hom =
      (toCommon F a t (t ≫ b) h).iso.hom := congrArg (fun d => d.iso.hom) he
  have hl := congrArg (fun m => m ≫ pullback.fst q (t ≫ b)) he'
  change (f.iso.hom ≫ (toCommon F b t (t ≫ b) rfl).iso.hom) ≫ pullback.fst _ _ =
    (toCommon F a t (t ≫ b) h).iso.hom ≫ pullback.fst _ _ at hl
  rw [Category.assoc, toCommon_fst, toCommon_fst, ← Category.assoc, hf,
    Category.assoc] at hl
  exact (show u ≫ e.iso.hom ≫ pullback.fst q b = u ≫ pullback.fst q a by
    rw [← hv, Category.assoc, hl, Category.assoc])

end Restrict

open GlobalFourMarked

private theorem local_fst (z : T ⟶ Patch ℂ) :
    (chartToLocal z).iso.inv ≫ pullback.fst (model).prestable.projection (z ≫ inclusion) =
      familyToOriginal ℂ z ≫ localInclusion ℂ 0 :=
  ((IsPullback.of_hasPullback (ProjectiveMarkedSmoothing.structureMorphism ℂ) z).paste_horiz
    (local_isPullback ℂ 0).flip).isoPullback_hom_fst

/-- The same restriction read in the original local family, before projectivization. -/
theorem local_reduction_identity {V : Scheme.{0}} (p : V ⟶ Spec (CommRingCat.of ℂ))
    (a b : T ⟶ Patch ℂ) (t : V ⟶ T) (h : t ≫ a = t ≫ b)
    (e : MarkedFamilyIso (familyProjection ℂ a) (familyProjection ℂ b)
      (familyMark ℂ a) (familyMark ℂ b))
    (u : V ⟶ BaseChangedFamily ℂ a) (hu : u ≫ familyProjection ℂ a = t) :
    u ≫ e.iso.hom ≫ familyToOriginal ℂ b = u ≫ familyToOriginal ℂ a := by
  let f := ((chartToLocal a).trans e).trans (chartToLocal b).symm
  have he : t ≫ a ≫ inclusion = t ≫ b ≫ inclusion := by
    rw [← Category.assoc, h, Category.assoc]
  have hv : (u ≫ (chartToLocal a).iso.inv) ≫ pullback.snd (model).prestable.projection
      (a ≫ inclusion) = t :=
    (Category.assoc _ _ _).trans ((congrArg (fun z => u ≫ z)
      (chartToLocal a).symm.hom_over).trans hu)
  have hd := reduction_identity model p (by decide) _ _ t he f _ hv
  change (u ≫ (chartToLocal a).iso.inv) ≫
    (((chartToLocal a).iso.hom ≫ e.iso.hom) ≫ (chartToLocal b).iso.inv) ≫ _ = _ at hd
  simp only [Category.assoc, Iso.inv_hom_id_assoc, local_fst] at hd
  apply (cancel_mono (localInclusion ℂ 0)).mp
  simp only [Category.assoc]
  exact hd

end WP.AlgebraicGeometry.MarkedCurves.FourChart
