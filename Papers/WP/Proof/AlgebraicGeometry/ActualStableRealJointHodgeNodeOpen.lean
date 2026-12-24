import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeRegularOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNodeGerm
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNodeInjection
/-! The first differential of the actual smoothed node is injective after shrinking
the coefficient base about the given singular point. -/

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


attribute [local instance] kernelPrime

theorem affine_regular {A : Type} [CommRing A] (b : Spec (CommRingCat.of A) ⟶ k) [Smooth b]
    (x : k ⟶ Spec (CommRingCat.of A)) (hx : x ≫ b = 𝟙 _) (a : A)
    (ha : algebraMap A (Localization.AtPrime (RingHom.ker (pull x))) a ≠ 0) :
    ∃ r : A, pull x r ≠ 0 ∧ algebraMap A (Localization.Away r) a ∈
      nonZeroDivisors (Localization.Away r) := by
  let _ := (pull b).toAlgebra
  have hb : Smooth (Spec.map (Spec.preimage b)) := by rw [Spec.map_preimage]; infer_instance
  let _ : Algebra.Smooth ℂ A :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hb)
  have he : (pull x).comp (pull b) = RingHom.id ℂ := by
    have e := congrArg Spec.preimage hx
    rw [Spec.preimage_comp,Spec.preimage_id] at e
    exact congrArg CommRingCat.Hom.hom e
  let p : A →ₐ[ℂ] ℂ := { pull x with commutes' := fun t => DFunLike.congr_fun he t }
  exact Hodge.Character.regular_near p a ha

variable {g n : ℕ} (h : 2 < 2 * g + n) (i : Charts h)
local notation "F" => StableMarkedFamilyOver.family (families h i)
local notation "p" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable (F))

variable {Z : Scheme.{0}} {j : Z ⟶ (families h i).family.prestable.curve} [Etale j]
    (C : ActualRelativeStandardNodeChart (families h i).family.prestable.projection j) (m : k ⟶ Z)

theorem node_principal (s : k ⟶ (families h i).base) (hs : s ≫ (families h i).ground = 𝟙 _)
    (z : k ⟶ pullback (p) s) (hz : z ≫ pullback.snd (p) s = 𝟙 _)
    (hn : ¬ SmoothAt (pullback.snd (p) s) (z o)) (hm : m ≫ j = z ≫ pullback.fst (p) s) :
    ∃ r : C.coeff, pull (special C m) r ≠ 0 ∧
      algebraMap C.coeff (Localization.Away r) C.smoothing ∈
        nonZeroDivisors (Localization.Away r) := by
  let _ : Smooth (families h i).ground := SmoothOfRelativeDimension.smooth (WP.dimension g n) _
  refine affine_regular (C.v ≫ (families h i).ground) (special C m) ?_
    C.smoothing (node_germ h i C m s hs z hz hn hm)
  have hv : special C m ≫ C.v = s := by
    rw [special,Category.assoc,Category.assoc,← C.projection_eq,← Category.assoc,hm,
      Category.assoc,pullback.condition,← Category.assoc,hz,Category.id_comp]
  rw [← Category.assoc,hv,hs]

theorem node_regular_fundamental
    (s : k ⟶ (families h i).base) (hs : s ≫ (families h i).ground = 𝟙 _)
    (z : k ⟶ pullback (p) s) (hz : z ≫ pullback.snd (p) s = 𝟙 _)
    (hn : ¬ SmoothAt (pullback.snd (p) s) (z o)) (hm : m ≫ j = z ≫ pullback.fst (p) s) :
    ∃ r : C.coeff, pull (special C m) r ≠ 0 ∧
      let S := Localization.Away r
      let a := algebraMap C.coeff S C.smoothing
      letI := actualUniversalNodeNativeAdjunctionModule S a
      Function.Injective (actualNodeFundamentalDifferential S a) := by
  obtain ⟨r,hr,ha⟩ := node_principal h i C m s hs z hz hn hm
  exact ⟨r,hr,GRR.fundamental_injective ha⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
