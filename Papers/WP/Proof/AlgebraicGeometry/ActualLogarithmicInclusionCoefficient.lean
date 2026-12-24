import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicDenseCanonicalInclusion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicMarkedIsoArbitraryBase
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalTransitionUnits

/-! The original inclusion into the marked logarithmic line has as its
coefficient the actual Cartier equation, up to multiplication by a unit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

open Opposite WP.Geometry.ModuleHomSheaf.LineFrame WP.Geometry.OriginalMarkedCartier

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {U : X.Opens} {M I : X.Modules}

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

private theorem eval_inclusion (i : I ⟶ unit X) (f : I.over U ≅ OU U)
    (a : Γ(M,U)) :
    frameCoefficientEquiv X I M f (le_refl U)
      (Scheme.Modules.Hom.app ((homUnitIso X M).inv ≫ mapHom X (unit X) M i (𝟙 M)) U a) =
    idealApp i U ((actualOpenFrameSections f le_rfl).symm 1) • a := by
  let b := (unitSectionLinearEquiv X M U).symm a
  let r : Γ(X,U) := idealApp i U ((actualOpenFrameSections f le_rfl).symm 1)
  change b.val.app (op (Over.mk (𝟙 U))) r = r • a
  let d := (b.val.app (op (Over.mk (𝟙 U)))).hom
  have h := d.map_smul r (1 : Γ(X,U))
  change d (r * (1 : Γ(X,U))) = r • (unitSectionLinearEquiv X M U b) at h
  rw [mul_one,show unitSectionLinearEquiv X M U b = a from
    (unitSectionLinearEquiv X M U).apply_symm_apply a] at h
  exact h

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)

private abbrev Y := F.prestable.curve
private abbrev σ := (actualStableMarkingDivisorIdeal F).subschemeι
private abbrev J := actualStableMarkingIdealModule F

private theorem marked_generator (V : (Y F).affineOpens) (t : Γ(Y F,V.val))
    (ht : (actualStableMarkingDivisorIdeal F).ideal V = Ideal.span {t})
    (hr : t ∈ nonZeroDivisorsRight Γ(Y F,V.val)) :
    ∃ f : (J F).over V.val ≅ OU V.val, ∃ u : Γ(Y F,V.val), IsUnit u ∧
      (inclusion (σ F)).app V.val ((actualOpenFrameSections f le_rfl).symm 1) = u * t := by
  obtain ⟨q,hq,hreg⟩ := actualCartierEquation_on_open (actualStableMarkingDivisorIdeal F) V t ht hr
  have hk : (σ F).ker = actualStableMarkingDivisorIdeal F := Scheme.IdealSheafData.ker_subschemeι _
  rw [← hk] at hq ht
  let f := actualOpenFrame_ofScheme (principalChartKernelIso (σ F) V.val.ι q hq hreg).symm
  let i := inclusion (σ F)
  let r : Γ(Y F,V.val) := i.app V.val ((actualOpenFrameSections f le_rfl).symm 1)
  have hmem (z : Γ(Y F,V.val)) : z ∈ Ideal.span {t} ↔ ∃ a, i.app V.val a = z := by
    rw [← ht]
    exact Set.ext_iff.mp (inclusion_range (σ F) V).symm z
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

set_option maxHeartbeats 1800000 in
-- Evaluate the logarithmic map on the local ideal generator and compare the two line frames.
/-- In arbitrary frames the actual inclusion multiplies coordinates by a unit
times the defining equation of the full marking divisor. -/
theorem actualLogarithmicInclusion_coefficient
    (V : (Y F).affineOpens) (t : Γ(Y F,V.val))
    (ht : (actualStableMarkingDivisorIdeal F).ideal V = Ideal.span {t})
    (hr : t ∈ nonZeroDivisorsRight Γ(Y F,V.val))
    (M : (Y F).Modules)
    (m : Γ(M,V.val) ≃ₗ[Γ(Y F,V.val)] Γ(Y F,V.val))
    (l : Γ(actualStableMarkedLogarithmicTwist F M,V.val) ≃ₗ[Γ(Y F,V.val)] Γ(Y F,V.val)) :
    ∃ u : Γ(Y F,V.val), IsUnit u ∧ ∀ a : Γ(M,V.val),
      l ((actualStableMarkedLogarithmicTwist_inclusion F M).app V.val a) = u * (t * m a) := by
  obtain ⟨f,r,hr',he⟩ := marked_generator F V t ht hr
  let p := frameCoefficientEquiv (Y F) (J F) M f (le_refl V.val)
  let d := m.symm ≪≫ₗ p.symm ≪≫ₗ l
  let u := ActualRelativeAffineCanonicalLine.linearFrameCoefficient d
  refine ⟨(u : Γ(Y F,V.val)) * r, u.isUnit.mul hr',fun a => ?_⟩
  let s := (actualStableMarkedLogarithmicTwist_inclusion F M).app V.val a
  have hd : p s = (r * t) • a :=
    (eval_inclusion (inclusion (σ F)) f a).trans (congrArg (fun x : Γ(Y F,V.val) => x • a) he)
  have hm : d (m (p s)) = l s := by
    simp only [d,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    rfl
  have h := d.map_smul (m (p s)) (1 : Γ(Y F,V.val))
  rw [smul_eq_mul,mul_one,hm,hd,map_smul,smul_eq_mul,smul_eq_mul] at h
  change l s = d 1 * r * (t * m a)
  rw [h,mul_comm _ (d 1),mul_assoc r,mul_assoc (d 1) r]

end WP.AlgebraicGeometry.MarkedCurves
