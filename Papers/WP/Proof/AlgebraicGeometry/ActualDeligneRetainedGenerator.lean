import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedAddition
import Papers.WP.Proof.AlgebraicGeometry.ActualLogarithmicInclusionCoefficient
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneTwistCurrying

/-! Frame generators under inclusion of the retained marking divisor. -/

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

variable {X : Scheme.{0}} {U : X.Opens} {I : X.Modules}

private abbrev OU (U : X.Opens) := SheafOfModules.unit (X.ringCatSheaf.over U)

private abbrev idealApp (i : I ⟶ unit X) (U : X.Opens) (s : Γ(I,U)) :
    Γ(X,U) := i.app U s

private theorem idealCoefficient (i : I ⟶ unit X) (f : I.over U ≅ OU U)
    (a : Γ(I,U)) :
    i.app U a = actualOpenFrameSections f le_rfl a *
      idealApp i U ((actualOpenFrameSections f le_rfl).symm 1) := by
  let v := actualOpenFrameSections f (le_refl U)
  let d := (i.val.app (op U)).hom.comp v.symm.toLinearMap
  have h := d.map_smul (v a) (1 : Γ(X,U))
  rw [smul_eq_mul,mul_one] at h
  change i.app U (v.symm (v a)) = _ at h
  rw [LinearEquiv.symm_apply_apply] at h
  exact h

private theorem marked_generator (D : X.IdealSheafData)
    (V : X.affineOpens) (t : Γ(X,V.val))
    (ht : D.ideal V = Ideal.span {t})
    (hr : t ∈ nonZeroDivisorsRight Γ(X,V.val)) :
    ∃ f : (ideal D.subschemeι).over V.val ≅ OU V.val, ∃ u : Γ(X,V.val), IsUnit u ∧
      (inclusion (D.subschemeι)).app V.val ((actualOpenFrameSections f le_rfl).symm 1) = u * t := by
  obtain ⟨q,hq,hreg⟩ := actualCartierEquation_on_open D V t ht hr
  have hk : (D.subschemeι).ker = D := Scheme.IdealSheafData.ker_subschemeι _
  rw [← hk] at hq ht
  let f := actualOpenFrame_ofScheme (principalChartKernelIso (D.subschemeι) V.val.ι q hq hreg).symm
  let i := inclusion (D.subschemeι)
  let r : Γ(X,V.val) := i.app V.val ((actualOpenFrameSections f le_rfl).symm 1)
  have hmem (z : Γ(X,V.val)) : z ∈ Ideal.span {t} ↔ ∃ a, i.app V.val a = z := by
    rw [← ht]
    exact Set.ext_iff.mp (inclusion_range (D.subschemeι) V).symm z
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp
    ((hmem r).mpr ⟨(actualOpenFrameSections f le_rfl).symm 1,rfl⟩)
  obtain ⟨a,ha⟩ := (hmem t).mp (Ideal.subset_span (Set.mem_singleton t))
  let w := actualOpenFrameSections f le_rfl a
  have he : w * r = t := (idealCoefficient i f a).symm.trans ha
  have hw : w * u = 1 := by
    apply isRightRegular_iff_mem_nonZeroDivisorsRight.mpr hr
    change w * u * t = 1 * t
    rw [mul_assoc,mul_comm u,← hu,one_mul]
    exact he
  exact ⟨f,u,IsUnit.of_mul_eq_one_right w hw,hu.trans (mul_comm _ _)⟩


set_option maxRecDepth 2600 in
set_option maxHeartbeats 2400000 in
-- Read the actual ideal inclusion on the two local generators of the Cartier ideals.
theorem factor_frame (V : F.prestable.curve.affineOpens) (s t : Γ(F.prestable.curve,V.val))
    (hs : (oldDivisor F k).ideal V = Ideal.span {s})
    (ht : (sectionAt F k).ker.ideal V = Ideal.span {t})
    (rs : s ∈ nonZeroDivisorsRight Γ(F.prestable.curve,V.val))
    (rt : t ∈ nonZeroDivisorsRight Γ(F.prestable.curve,V.val)) :
    ∃ (a : (markingIdealModule Y).over V.val ≅ OU V.val)
      (b : (actualStableMarkingIdealModule F).over V.val ≅ OU V.val),
      ∃ w : Γ(F.prestable.curve,V.val), IsUnit w ∧
        (oldMap F k).app V.val ((actualOpenFrameSections b le_rfl).symm 1) =
          (w * t) • (actualOpenFrameSections a le_rfl).symm 1 := by
  have he : (actualStableMarkingDivisorIdeal F).ideal V = Ideal.span {s * t} := by
    rw [sum_divisor F k, ideal_mul, Pi.mul_apply, hs, ht, Ideal.span_singleton_mul_span_singleton]
  obtain ⟨a,u,⟨u,rfl⟩,ha⟩ := marked_generator (oldDivisor F k) V s hs rs
  obtain ⟨b,v,hv,hb⟩ := marked_generator (actualStableMarkingDivisorIdeal F) V _ he (mul_mem rs rt)
  refine ⟨a,b,v * (↑(u⁻¹) : Γ(F.prestable.curve,V.val)),hv.mul (u⁻¹).isUnit,?_⟩
  let i := inclusion (oldSub F k)
  let z := (actualOpenFrameSections b le_rfl).symm 1
  let x := (actualOpenFrameSections a le_rfl).symm 1
  let r := v * (↑(u⁻¹) : Γ(F.prestable.curve,V.val)) * t
  apply BaseChange.inclusion_injective (oldSub F k) V.val
  have hm : i.app V.val ((oldMap F k).app V.val z) = (inclusion (Fresh.full F)).app V.val z :=
    congrArg (fun f : ideal (Fresh.full F) ⟶ unit F.prestable.curve => f.app V.val z)
      (Divisor.mapIdeal_inclusion (previous_le F k))
  exact (hm.trans hb).trans (Eq.trans (show v * (s * t) = r * (↑u * s) by
    dsimp [r]
    calc
      _ = v * (s * t) * ((↑(u⁻¹) : Γ(F.prestable.curve,V.val)) * ↑u) := by
        rw [Units.inv_mul, mul_one]
      _ = _ := by ring) ((congrArg (r * ·) ha.symm).trans
        (((i.val.app (op V.val)).hom.map_smul r x).symm)))

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
