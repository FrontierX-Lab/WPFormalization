import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeParameters
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNewton

/-! The smoothing element of an arbitrary étale chart is nonzero in the coefficient
local ring at each actual node of the stable atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet PencilSlice StableMarkedFamilyOver Forget.Fibre StableReal
local notation "k" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

attribute [local instance] ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

local instance kernelPrime {R : Type} [CommRing R] (p : R →+* ℂ) :
    (RingHom.ker p).IsPrime := RingHom.ker_isPrime p

theorem jet_nonzero {R : Type} [CommRing R] (p : R →+* ℂ) (u : R →+* TrivSqZeroExt ℂ ℂ)
    (hu : ∀ a, (u a).fst = p a) (a : R) (h : (u a).snd ≠ 0) :
    algebraMap R (Localization.AtPrime (RingHom.ker p)) a ≠ 0 := by
  intro he
  obtain ⟨b,hb⟩ := (IsLocalization.map_eq_zero_iff (RingHom.ker p).primeCompl _ _).mp he
  have hn : (u b.val).fst ≠ 0 := by rw [hu]; exact b.property
  have ht : u b.val * u a = 0 := by rw [← map_mul,hb,map_zero]
  have ha : (u a).fst = 0 := (mul_eq_zero.mp
    (congrArg TrivSqZeroExt.fst ht : (u b.val).fst * (u a).fst = 0)).resolve_left hn
  have h₂ := congrArg TrivSqZeroExt.snd ht
  simp only [TrivSqZeroExt.snd_mul,ha,MulOpposite.op_zero,zero_smul,add_zero,
    smul_eq_mul,TrivSqZeroExt.snd_zero] at h₂
  exact h ((mul_eq_zero.mp h₂).resolve_left hn)

variable {g n : ℕ} (h : 2 < 2 * g + n) (i : Charts h)
local notation "F" => StableMarkedFamilyOver.family (families h i)
local notation "p" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable (F))

variable {Z : Scheme.{0}} {j : Z ⟶ (families h i).family.prestable.curve} [Etale j]
    (C : ActualRelativeStandardNodeChart (families h i).family.prestable.projection j) (m : k ⟶ Z)

theorem node_jet (s : k ⟶ (families h i).base) (hs : s ≫ (families h i).ground = 𝟙 _)
    (z : k ⟶ pullback (p) s) (hz : z ≫ pullback.snd (p) s = 𝟙 _)
    (hn : ¬ SmoothAt (pullback.snd (p) s) (z o)) (hm : m ≫ j = z ≫ pullback.fst (p) s) :
    ∃ u : D ⟶ Spec (CommRingCat.of C.coeff), red ≫ u = special C m ∧
      (pull u C.smoothing).snd ≠ 0 := by
  have hc : ∀ L : StableMarkedCurveFamily D g n, AtlasAt (families h) Jet.base L := by
    intro L
    exact StableReal.covers h Jet.base L
  obtain ⟨t,ht,_,hno,_⟩ := SmoothingDensity.independent_tangent (families h) i s hs z hz hn hc
  have he : red ≫ t = special C m ≫ C.v := by
    rw [ht,special,Category.assoc,Category.assoc,← C.projection_eq,← Category.assoc,hm,
      Category.assoc,pullback.condition,← Category.assoc,hz,Category.id_comp]
  obtain ⟨u,hu,hu'⟩ := Jet.lift C.v t (special C m) he
  have hfail : ¬ ∃ v, red ≫ v = m ≫ j ∧ v ≫ (p) = u ≫ C.v := by
    rw [hu',hm]
    exact hno
  exact ⟨u,hu,fun hu₀ => hfail ((criterion C m u hu hfail u hu).mpr hu₀)⟩

theorem node_germ (s : k ⟶ (families h i).base) (hs : s ≫ (families h i).ground = 𝟙 _)
    (z : k ⟶ pullback (p) s) (hz : z ≫ pullback.snd (p) s = 𝟙 _)
    (hn : ¬ SmoothAt (pullback.snd (p) s) (z o)) (hm : m ≫ j = z ≫ pullback.fst (p) s) :
    algebraMap C.coeff (Localization.AtPrime (RingHom.ker (pull (special C m))))
      C.smoothing ≠ 0 := by
  obtain ⟨u,hu,ha⟩ := node_jet h i C m s hs z hz hn hm
  refine jet_nonzero _ (pull u) ?_ _ ha
  intro a
  rw [← hu,pull,pull,Spec.preimage_comp,red,sp,Spec.preimage_map]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
