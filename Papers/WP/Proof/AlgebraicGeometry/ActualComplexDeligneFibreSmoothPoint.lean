import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRankSource
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFieldPullback

/-! Detect the smooth locus at one specified point in the actual geometric fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

open SmoothingDensity

namespace Submersion

theorem fibre_smooth_iff {X : Scheme.{0}} (F : StableMarkedCurveFamily X g n)
    (b : k ⟶ X) (a : ↥(pullback F.prestable.projection b)) :
    letI := F.prestable.lfp
    SmoothAt (pullback.snd F.prestable.projection b) a ↔
      pullback.fst F.prestable.projection b a ∈ F.prestable.projection.smoothLocus := by
  let f := F.prestable.projection
  let p := pullback.snd f b
  let _ := F.prestable.lfp
  let _ := F.prestable.proper
  let x := IsLocalRing.closedPoint ℂ
  constructor
  · intro ha
    obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback p ((k).fromSpecResidueField x)) a
      (IsLocalRing.closedPoint ((k).residueField x))
      (by rw [show p a = x from Subsingleton.elim _ _,Scheme.fromSpecResidueField_apply])
    have hw' := smoothAt_of_fieldPullback
      (IsPullback.of_hasPullback p ((k).fromSpecResidueField x)) w (hw.symm ▸ ha)
    have hm := actualMarkedSmoothLocus_of_fibreLift F (IsPullback.of_hasPullback f b) x w hw'
    change pullback.fst f b (pullback.fst p ((k).fromSpecResidueField x) w) ∈ _ at hm
    rwa [hw] at hm
  intro ha
  let t := f.smoothLocus.ι
  let u := pullback.fst f b
  let y : f.smoothLocus := ⟨u a,ha⟩
  have ht : Smooth (t ≫ f) := smoothLocus_openRestriction_smooth _
  have hd := RationalGluing.smooth_open_dimension F t
  let H := IsPullback.of_hasPullback t u
  obtain ⟨v,_,hv⟩ := Scheme.exists_preimage_of_isPullback H y a rfl
  exact ⟨_,pullback.snd t u,inferInstance,v,hv,
    MorphismProperty.of_isPullback (H.paste_vert (IsPullback.of_hasPullback f b)) hd⟩

end Submersion
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
