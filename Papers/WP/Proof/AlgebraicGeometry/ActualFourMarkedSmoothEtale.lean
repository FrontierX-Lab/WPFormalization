import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedIrreducibleLift
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! Every ordered affine conic chart is an isomorphism over the smooth locus. -/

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

variable {S : Scheme.{0}} (p : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S 0 4)
  (π : Equiv.Perm (Fin 4)) {Y : Over (pullback p base)}
  (e : (actualStableChartComparison p base F (affineChart π)).obj.RepresentableBy Y)
local notation "d" => Y.hom ≫ pullback.fst p base


private theorem iso_of_section {U V : Scheme.{0}} (f : U ⟶ V) [Mono f] (s : V ⟶ U)
    (h : s ≫ f = 𝟙 _) : IsIso f := by
  refine ⟨s, (cancel_mono f).mp ?_, h⟩
  rw [Category.assoc, h, Category.comp_id, Category.id_comp]

include e in
/-- Irreducible tests lift uniquely and globally, without a base extension. -/
theorem iso_after_irreducible [Mono d] (t : T ⟶ S)
    (h : ActualMarkedIrreducibleFibres (cartesianStableFamily F t)) :
    IsIso (pullback.snd d t) := by
  obtain ⟨s, hs⟩ := lift_irreducible p F π e t h
  have ht : s ≫ d = 𝟙 T ≫ t := by rw [hs, Category.id_comp]
  exact iso_of_section _ (pullback.lift _ _ ht) (pullback.lift_snd _ _ _)

include e in
/-- The projection itself is an isomorphism for every irreducible family. -/
theorem iso_of_irreducible [Mono d] (h : ActualMarkedIrreducibleFibres F) : IsIso d := by
  obtain ⟨z, hz, ⟨b⟩⟩ := irreducible_lift p F h π
  let w := z ≫ toMarkedBase ℂ
  have hw : 𝟙 S ≫ p = w ≫ base := (Category.id_comp _).trans hz
  let u : Over.mk (pullback.lift (𝟙 S) w hw) ⟶ Y :=
    (e.homEquiv (X := Over.mk (pullback.lift (𝟙 S) w hw))).symm
      ((actualStableChartPointEquiv p base F (affineChart π) _ w hw).symm
        ((cartesianStableFamilyIdentity.app F).hom ≫ b))
  apply iso_of_section _ u.left
  rw [← Category.assoc, Over.w]
  exact pullback.lift_fst _ _ _

include e in
theorem iso_after_smooth [Mono d] (t : T ⟶ S)
    (h : SmoothOfRelativeDimension 1 (pullback.snd F.prestable.projection t)) :
    IsIso (pullback.snd d t) := by
  have : SmoothOfRelativeDimension 1 (cartesianStableFamily F t).prestable.projection := h
  exact iso_after_irreducible p F π e t
    (actualMarkedIrreducibleFibres_of_smooth (t ≫ p) (cartesianStableFamily F t))

/-- Smooth open of an arbitrary test family, which may also contain nodal fibres. -/
def smoothPart : S.Opens :=
  let : IsProper F.prestable.projection := F.prestable.proper
  actualSmoothFamilyOpen F.prestable.projection 1

include e in
/-- Each conic chart is étale on the full preimage of the smooth locus. -/
theorem etale_on_smooth [Mono d] :
    IsIso (pullback.snd d (smoothPart F).ι) ∧ Etale (pullback.snd d (smoothPart F).ι) ∧
      Etale (pullback.fst d (smoothPart F).ι ≫ d) := by
  let : IsProper F.prestable.projection := F.prestable.proper
  let : Flat F.prestable.projection := F.prestable.flat
  let : LocallyOfFinitePresentation F.prestable.projection := F.prestable.lfp
  have hi := iso_after_smooth p F π e (smoothPart F).ι
    ((actualSmoothFamilyOpen_iff _ _ _).mp Set.Subset.rfl)
  refine ⟨hi, inferInstance, ?_⟩
  rw [pullback.condition]
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves.FourChart
