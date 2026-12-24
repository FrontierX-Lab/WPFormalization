import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicMarkedIsoArbitraryBase
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasFamilyIsoComposition
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasFamilyIsoScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedLogarithmicComposition
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedLogarithmicFamilyIsoBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkingIdealFamilyIsoComposition
import Papers.WP.Proof.Geometry.ActualModuleHomPullbackTransport

/-! Coherence of the original logarithmic line without finiteness hypotheses on the base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

local notation "dualLine" => actualStableCanonicalModuleLine_arbitraryBase
local notation "omegaBase" => actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase
local notation "logLine" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "logBase" => actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase

variable {R : Type} [CommRing R] {g n : ℕ}

private abbrev omegaIso {F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
      H.prestable.marks F.prestable.marks) :=
  actualStableCanonicalModuleLine_familyIso_arbitraryBase (F := F) (H := H) a

private abbrev logIso {F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
      H.prestable.marks F.prestable.marks) :=
  actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := F) (H := H) a

section Choice

variable (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private theorem separated : F.prestable.curve.IsSeparated := by
  let := F.prestable.proper
  refine ⟨?_⟩
  rw [← terminal.comp_from F.prestable.projection]
  infer_instance

private def atlas (x : F.prestable.curve) :
    ActualRelativeCanonicalModuleFrame F.prestable.projection x := by
  let := F.prestable.proper
  let := F.prestable.flat
  let := F.prestable.lfp
  exact actualRelativeCanonicalModuleFrameChoice_arbitraryBase F.prestable.projection
    (fun K _ b => (F.prestable.geometricFibres K b).nodal) x

variable (S : Type) [CommRing S] [Algebra R S]

local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))

private def scalarAtlas :
    (Scheme.Modules.pullback (pullback.fst F.prestable.projection f)).obj (dualLine F) ≅
      dualLine (cartesianStableFamily F f) := by
  let := separated F
  exact actualCanonicalModuleAtlasLine_baseChangeIso (S := S)
    (atlas F) (atlas (cartesianStableFamily F f))

private theorem scalarAtlas_eq : omegaBase F f = scalarAtlas F S := by
  have hA : actualAffineMapAlgebra f = ‹Algebra R S› := by
    unfold actualAffineMapAlgebra
    rw [Spec.preimage_map]
    exact toAlgebra_algebraMap
  have h (A B : Algebra R S) (he : A = B) :
      HEq (letI := A; scalarAtlas F S) (letI := B; scalarAtlas F S) := by
    cases he
    rfl
  unfold actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase
  rw [eq_mpr_eq_cast]
  exact eq_of_heq ((cast_heq _ _).trans (h _ _ hA))

end Choice

section Marked

variable {F H J : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
      H.prestable.marks F.prestable.marks)
    (b : MarkedFamilyIso J.prestable.projection H.prestable.projection
      J.prestable.marks H.prestable.marks)

private theorem omegaIso_comp :
    (Scheme.Modules.pullback b.iso.hom).mapIso (omegaIso (F := F) (H := H) a) ≪≫
      omegaIso (F := H) (H := J) b =
    (Scheme.Modules.pullbackComp b.iso.hom a.iso.hom).app (dualLine F) ≪≫
      omegaIso (F := F) (H := J) (b.trans a) := by
  let := separated F
  let := separated H
  let := separated J
  exact actualCanonicalModuleAtlasLine_familyIso_comp_anyChoice a.iso a.hom_over b.iso b.hom_over
    (atlas F) (atlas H) (atlas J)

set_option maxHeartbeats 950000 in
-- Combine the genuine marking ideal and canonical sheaf comparison through the Hom transport.
/-- Composition on the canonical logarithmic line remembers all the original markings. -/
theorem marked_comp :
    (Scheme.Modules.pullback b.iso.hom).mapIso (logIso (F := F) (H := H) a) ≪≫
      logIso (F := H) (H := J) b =
    (Scheme.Modules.pullbackComp b.iso.hom a.iso.hom).app (logLine F) ≪≫
      logIso (F := F) (H := J) (b.trans a) := by
  let p := a.iso.hom
  let t := b.iso.hom
  let I := actualStableMarkingIdealModule F
  let α := Scheme.Modules.pullbackComp t p
  let i₁ := actualStableMarkingIdealModule_familyIso (F := F) (H := H) a
  let i₂ := actualStableMarkingIdealModule_familyIso (F := H) (H := J) b
  let i₀ := actualStableMarkingIdealModule_familyIso (F := F) (H := J) (b.trans a)
  let m₁ := omegaIso (F := F) (H := H) a
  let m₂ := omegaIso (F := H) (H := J) b
  let m₀ := omegaIso (F := F) (H := J) (b.trans a)
  have hI : (α.app I).symm ≪≫ (Scheme.Modules.pullback t).mapIso i₁ ≪≫ i₂ = i₀ :=
    (congrArg ((α.app I).symm ≪≫ ·)
      (actualStableMarkingIdealModule_familyIso_comp (F := F) (H := H) (J := J) a b)).trans
      (Iso.symm_self_id_assoc _ _)
  have hM : (α.app (dualLine F)).symm ≪≫ (Scheme.Modules.pullback t).mapIso m₁ ≪≫ m₂ = m₀ :=
    (congrArg ((α.app (dualLine F)).symm ≪≫ ·)
      (omegaIso_comp (F := F) (H := H) (J := J) a b)).trans (Iso.symm_self_id_assoc _ _)
  apply Iso.ext
  change (Scheme.Modules.pullback t).map (transport p i₁ m₁) ≫ transport t i₂ m₂ =
    α.hom.app (homSheaf F.prestable.curve I (dualLine F)) ≫ transport (t ≫ p) i₀ m₀
  rw [← hI, ← hM, transport_comp]
  exact (Iso.hom_inv_id_assoc (α.app (homSheaf F.prestable.curve I (dualLine F))) _).symm

end Marked

section Scalar

variable (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (S T : Type) [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
    [Algebra R T] [IsScalarTower R S T]

local notation "i" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "j" => Spec.map (CommRingCat.ofHom (algebraMap S T))
local notation "k" => Spec.map (CommRingCat.ofHom (algebraMap R T))
local notation "step" => cartesianStableFamily F i
private abbrev associator := actualMarkedScalarPullbackCompIso (S := S) (T := T)
  F.prestable.projection F.prestable.marks F.prestable.section_eq
local notation "assoc" => associator F S T

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1250000 in
-- Pullback along each of the three affine scalar maps uses its actual spectrum coordinates.
/-- The direct and iterated logarithmic comparisons agree on the original marked associator. -/
theorem scalar_comp :
    (actualCanonicalModuleAtlasScalarCompositionPullback (S := S) (T := T)
      F.prestable.projection).app (logLine F) ≪≫
        (Scheme.Modules.pullback (pullback.fst (step).prestable.projection j)).mapIso
          (logBase F i) ≪≫ logBase step j =
    (Scheme.Modules.pullback (assoc).iso.hom).mapIso (logBase F k) ≪≫
      logIso (F := cartesianStableFamily F k) (H := cartesianStableFamily step j) assoc := by
  have h : j ≫ i = k := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun r => (IsScalarTower.algebraMap_apply R S T r).symm
  have ha : (assoc).iso.hom ≫ pullback.fst F.prestable.projection k =
      pullback.fst (step).prestable.projection j ≫ pullback.fst F.prestable.projection i :=
    actualAffineScalarPullbackCompIso_fst (S := S) (T := T) F.prestable.projection
  refine actualStableMarkedLogarithmicTwist_baseChangeIso_comp F i j k h assoc ha
    (omegaBase F i) (omegaBase step j) (omegaBase F k)
    (omegaIso (F := cartesianStableFamily F k) (H := cartesianStableFamily step j) assoc) ?_
  rw [scalarAtlas_eq F S, scalarAtlas_eq step T, scalarAtlas_eq F T]
  let := separated F
  exact actualCanonicalModuleAtlasLine_baseChangeIso_comp
    (atlas F) (atlas step) (atlas (cartesianStableFamily F k))
    (atlas (cartesianStableFamily step j))

end Scalar

section Cartesian

variable {S : Type} [CommRing S] {F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))
    (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
      H.prestable.marks F.prestable.marks)

private abbrev pF := pullback.fst F.prestable.projection f
private abbrev pH := pullback.fst H.prestable.projection f
private abbrev F' := cartesianStableFamily F f
private abbrev H' := cartesianStableFamily H f

variable
    (a' : MarkedFamilyIso (H' (H := H) f).prestable.projection (F' (F := F) f).prestable.projection
      (H' (H := H) f).prestable.marks (F' (F := F) f).prestable.marks)
    (ha : a'.iso.hom ≫ pF (F := F) f = pH (H := H) f ≫ a.iso.hom)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1450000 in
-- The four source and target modules are attached to different actual total schemes.
/-- Marked isomorphisms commute with arbitrary affine changes of the base on the same line. -/
theorem marked_scalar :
    (inverseImagePathIso a.iso.hom (pH (H := H) f) (pF (F := F) f) a'.iso.hom ha).app
      (logLine F) ≪≫ (Scheme.Modules.pullback (pH (H := H) f)).mapIso
        (logIso (F := F) (H := H) a) ≪≫ logBase H f =
    (Scheme.Modules.pullback a'.iso.hom).mapIso (logBase F f) ≪≫
      logIso (F := F' (F := F) f) (H := H' (H := H) f) a' := by
  refine actualStableMarkedLogarithmicTwist_familyIso_baseChange (F := F) (H := H) f a a' ha
    (omegaIso (F := F) (H := H) a) (omegaBase H f) (omegaBase F f)
    (omegaIso (F := F' (F := F) f) (H := H' (H := H) f) a') ?_
  let := actualAffineMapAlgebra f
  revert a' ha
  rw [← actualAffineMapAlgebra_SpecMap f]
  intro a' ha
  rw [scalarAtlas_eq F S, scalarAtlas_eq H S]
  let := separated F
  let := separated H
  exact actualCanonicalModuleAtlasLine_familyIso_baseChange (S := S)
    a.iso a.hom_over a'.iso a'.hom_over ha (atlas F) (atlas H)
    (atlas (cartesianStableFamily F (Spec.algebraMap R S)))
    (atlas (cartesianStableFamily H (Spec.algebraMap R S)))

end Cartesian

end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
