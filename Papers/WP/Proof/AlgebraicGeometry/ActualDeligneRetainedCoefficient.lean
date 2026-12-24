import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedGenerator

/-! The omitted section is the exact zero divisor of the logarithmic inclusion. -/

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
local notation "M" => actualStableCanonicalModuleLine_arbitraryBase F

set_option maxRecDepth 2600 in
set_option maxHeartbeats 1600000 in
-- The internal Hom acts on the original ideal generators by precomposition.
theorem coefficient (V : F.prestable.curve.affineOpens) (s t : Γ(F.prestable.curve,V.val))
    (hs : (oldDivisor F k).ideal V = Ideal.span {s})
    (ht : (sectionAt F k).ker.ideal V = Ideal.span {t})
    (rs : s ∈ nonZeroDivisorsRight Γ(F.prestable.curve,V.val))
    (rt : t ∈ nonZeroDivisorsRight Γ(F.prestable.curve,V.val))
    (c : Γ(canonicalLogarithmicLine Y,V.val) ≃ₗ[Γ(F.prestable.curve,V.val)]
      Γ(F.prestable.curve,V.val))
    (e : Γ(L,V.val) ≃ₗ[Γ(F.prestable.curve,V.val)] Γ(F.prestable.curve,V.val)) :
    ∃ w : Γ(F.prestable.curve,V.val), IsUnit w ∧ ∀ a,
      e ((inclusionLine F k).app V.val a) = w * (t * c a) := by
  obtain ⟨a,b,w,hw,he⟩ := factor_frame F k V s t hs ht rs rt
  let p := frameCoefficientEquiv F.prestable.curve (markingIdealModule Y) M a (le_refl V.val)
  let q := frameCoefficientEquiv F.prestable.curve (actualStableMarkingIdealModule F)
    M b (le_refl V.val)
  let d := c.symm ≪≫ₗ p ≪≫ₗ q.symm ≪≫ₗ e
  let u := ActualRelativeAffineCanonicalLine.linearFrameCoefficient d
  refine ⟨(u : Γ(F.prestable.curve,V.val)) * w,u.isUnit.mul hw,fun x => ?_⟩
  let z := (inclusionLine F k).app V.val x
  have hz : q z = (w * t) • p x := by
    let φ : HomSection F.prestable.curve (markingIdealModule Y) M V.val := x
    let f := (φ.val.app (op (Over.mk (𝟙 V.val)))).hom
    change f ((oldMap F k).app V.val ((actualOpenFrameSections b le_rfl).symm 1)) =
      (w * t) • f ((actualOpenFrameSections a le_rfl).symm 1)
    rw [he, map_smul]
  have hg : d (c x) = e (q.symm (p x)) := by
    simp only [d,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    rfl
  have hu := d.map_smul (c x) (1 : Γ(F.prestable.curve,V.val))
  rw [smul_eq_mul,mul_one,hg,smul_eq_mul] at hu
  change e z = d 1 * w * (t * c x)
  rw [← q.symm_apply_apply z, hz, map_smul, map_smul, smul_eq_mul, hu]
  ring

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
