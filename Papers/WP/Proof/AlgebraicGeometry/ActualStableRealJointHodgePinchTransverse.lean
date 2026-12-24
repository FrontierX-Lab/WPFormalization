import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNodeNormal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchFibre

/-! Transversality of smoothing at the actual image of a pinching. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.UniversalSmoothing.GRR

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
local notation "k" => Spec (CommRingCat.of K)
local notation:max "pt " A:max => Spec (CommRingCat.of A)

open ComplexEtale StableReal
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ} (r : 2 < 2 * (g + 1) + n)
    (C : StableMarkedCurveFamily (S₀) g (n + 2)) (P : Pinch.Pair C)

open ComplexEtale.Smoothing ComplexEtale.Forget.Fibre ComplexEtale.Forget.Fibre.Jet
open WP.AlgebraicGeometry.UniversalSmoothing
attribute [local instance] ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

variable (i : Charts r) (s : (S₀) ⟶ (families r i).base)
    (w : Pinch.family C P ⟶ cartesianStableFamily (families r i).family s)

def imageNode : (S₀) ⟶ pullback (families r i).family.prestable.projection s := P.base ≫ w.iso.hom

theorem image_section :
    imageNode r C P i s w ≫ pullback.snd (families r i).family.prestable.projection s = 𝟙 _ := by
  have h : w.iso.hom ≫ pullback.snd (families r i).family.prestable.projection s = P.d :=
    w.hom_over
  rw [imageNode,Category.assoc,h,Pinch.base_section]

theorem image_singular :
    ¬ SmoothAt (pullback.snd (families r i).family.prestable.projection s)
      ((imageNode r C P i s w) o) :=
  singular_image C P (pullback.snd (families r i).family.prestable.projection s) w.iso w.hom_over

set_option maxHeartbeats 900000 in
-- Compare the actual image point with the coefficient ring of its relative node chart.
theorem transverse_node (hs : s ≫ (families r i).ground = 𝟙 _) :
    ∃ (Z : Scheme.{0}) (j : Z ⟶ (families r i).family.prestable.curve)
      (A : ActualRelativeStandardNodeChart (families r i).family.prestable.projection j)
      (m : (S₀) ⟶ Z) (t : A.coeff),
      Etale j ∧ m ≫ j =
          imageNode r C P i s w ≫ pullback.fst (families r i).family.prestable.projection s ∧
        pull (special A m) A.smoothing = 0 ∧
        (∃ u : D ⟶ Spec (CommRingCat.of A.coeff), red ≫ u = special A m ∧
          (pull u A.smoothing).snd ≠ 0) ∧
        pull (special A m) t ≠ 0 ∧
        algebraMap A.coeff (Localization.Away t) A.smoothing ∈
          nonZeroDivisors (Localization.Away t) := by
  let z := imageNode r C P i s w
  have hz := image_section r C P i s w
  have hn := image_singular r C P i s w
  obtain ⟨Z,j,A,m,t,hj,hm,ht,ha,_⟩ := node_atlas r i s hs z hz hn
  exact ⟨Z,j,A,m,t,hj,hm,node_special_zero r i A m s hs z hz hn hm,
    node_jet r i A m s hs z hz hn hm,ht,ha⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
