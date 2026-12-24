import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedExactness
import Papers.WP.Proof.AlgebraicGeometry.ActualPointedFiniteProjectionAfterLocalCover

/-! All prescribed jets lift over every local complex algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained


open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.AlgebraicGeometry.CurveGenus

local notation:max "pt " R:max => Spec (CommRingCat.of R)


open WP.Geometry.GroundSections WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.ProjectiveH1 WP.Geometry.ModuleHomSheaf.Gluing


open PrestableLog

open Scheme.IdealSheafData
open Opposite WP.Geometry.ModuleHomSheaf.LineFrame WP.Geometry.OriginalMarkedCartier
open WP.Geometry.SectionConormal.Comparison

variable {R : Type} [CommRing R] {g n : ℕ} (F : StableMarkedCurveFamily (pt R) g (n + 1))
    (k : Fin (n + 1))

local notation "Y" => Relative.retained F k
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase F

open ArbitraryLogarithmic Coefficients
local notation "O" => Relative.O F k (logarithmicFiniteFrames Y)
local notation "P" => Fresh.coverOf F
local notation "A" => LogarithmicFiniteFrames.frame (logarithmicFiniteFrames Y)
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame
  (actualStableLogarithmicFiniteFrames_arbitraryBase F)
local notation "ι" => inclusionLine F k


open WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1
namespace Relative

variable (Z : LogarithmicFiniteFrames (retained F k))

theorem native_zero_complex [IsLocalRing R] [Algebra ℂ R]
    (hr : 2 < 2 * g + n) (d : ℕ) (hd : 2 ≤ d) :
    Subsingleton (actualNativeAffineModuleCohomology (q F) (power F k Z d) 1) := by
  obtain ⟨T,hT,b,hFlat,ρ,f,hFinite,hf⟩ := actualPointedFiniteProjectionAfterLocalCover F
  let _ : IsLocalRing T := hT
  let _ : Algebra R T := (Spec.preimage b).hom.toAlgebra
  let _ : Module.FaithfullyFlat R T := hFlat
  have hb : Spec.algebraMap R T = b := Spec.map_preimage b
  let _ : CharZero (IsLocalRing.ResidueField T) :=
    charZero_of_injective_ringHom (((algebraMap T (IsLocalRing.ResidueField T)).comp
      (algebraMap R T)).comp (algebraMap ℂ R)).injective
  have hp : ∃ e : pullback (q F) (Spec.algebraMap R T) ⟶ Line ℚ T ρ,
      IsFinite e ∧ e ≫ toBase ℚ T ρ = pullback.snd (q F) (Spec.algebraMap R T) := by
    rw [hb]
    exact ⟨f,hFinite,hf⟩
  obtain ⟨e,he,he'⟩ := hp
  exact zero_of_cover F k Z e he' hr d hd

end Relative

namespace Chart
variable {F k} (c : Chart F k)

theorem covers_complex [IsLocalRing R] [Algebra ℂ R]
    (hr : 2 < 2 * g + n) (d : ℕ) (hd : 2 ≤ d) :
    letI := c.algebra
    CoversJets (actualStablePowerPiece F d) (c.readJet d) :=
  Coefficients.coversJets (X := F.prestable.curve) (M := canonicalLogarithmicLine Y) (N := L)
    O A P B ι (logarithmicFiniteFrames Y).covers
    (actualStableLogarithmicFiniteFrames_arbitraryBase F).covers F.prestable.projection
    c.hi c.hj c.t c.factor (sectionAt F k) c.contains (fun U => inclusionLine_iso F k U.ι) d
    (Relative.native_zero_complex F k (logarithmicFiniteFrames Y) hr d hd)

end Chart

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
