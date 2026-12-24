import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSubmersionAE

/-! Complex rank over every smooth source fibre. -/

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

theorem good_of_smooth {X : Scheme.{0}} (F : StableMarkedCurveFamily X g n)
    (b : k ⟶ X) (h : Smooth (cartesianStableFamily F b).prestable.projection) :
    b (IsLocalRing.closedPoint ℂ) ∈ good F := by
  let f := F.prestable.projection
  let p := pullback.snd f b
  let _ := F.prestable.lfp
  let _ := F.prestable.proper
  let G := cartesianStableFamily F b
  have _ : Smooth (𝟙 _ ≫ G.prestable.projection) := by rw [Category.id_comp]; exact h
  have hd := RationalGluing.smooth_open_dimension G (𝟙 _)
  rw [Category.id_comp] at hd
  let _ : SmoothOfRelativeDimension 1 (pullback.snd p ((k).fromSpecResidueField
      (IsLocalRing.closedPoint ℂ))) := MorphismProperty.pullback_snd _ _ hd
  let x := IsLocalRing.closedPoint ℂ
  apply (mem_actualProperFibreContainedOpen f f.smoothLocus _).mpr
  intro z hz
  obtain ⟨a,ha,hb⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback f b) z x hz
  obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback p ((k).fromSpecResidueField x)) a
    (IsLocalRing.closedPoint ((k).residueField x))
    (by rw [show p a = x from hb,Scheme.fromSpecResidueField_apply])
  have hs := smoothAt_of_smooth (pullback.snd p ((k).fromSpecResidueField x)) w
  have hm := actualMarkedSmoothLocus_of_fibreLift F (IsPullback.of_hasPullback f b) x w hs
  change pullback.fst f b (pullback.fst p ((k).fromSpecResidueField x) w) ∈ _ at hm
  rw [hw,ha] at hm
  exact hm

end Submersion

namespace Projection

variable {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n} (F : Projection H Q P)

theorem complex_rank_source (hr : 2 < 2 * g + n) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    (h : Smooth (Q.curve i z).prestable.projection) :
    Function.Surjective (fderiv ℂ (F.onChart i) z) := by
  let U := good (Q.family i).family
  have hu := Submersion.good_of_smooth (Q.family i).family ((Q i).coordinates.point z) h
  let _ := reduced_piece Q i
  let D := H.obj (Q.family i)
  let L := F i
  let C := L.chart.span
  have hs := Submersion.smooth_open hr D C
    (Submersion.chart Q hZ i) (Submersion.chart P hY (F.onIndex i)) L.chart.etale U.ι
    (good_smooth (Q.family i).family)
  have hi : Set.range ((Q i).coordinates.point z) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
    exact hu
  let y := IsOpenImmersion.lift U.ι ((Q i).coordinates.point z) hi
  have he : L.point z ≫ C.left = y ≫ U.ι :=
    (L.left z hz).trans (IsOpenImmersion.lift_fac _ _ hi).symm
  obtain ⟨f,hf,hf₀,hf'⟩ := L.section_of_smooth hz (pullback.fst C.left U.ι)
    (pullback.lift (L.point z) y he) (pullback.lift_fst _ _ _) hs
  have hE : F.onChart i ∘ f =ᶠ[𝓝 (F.onChart i z)] id := hf'
  have hd := hE.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (show DifferentiableAt ℂ (F.onChart i) (f (F.onChart i z)) by
    rw [show f (F.onChart i z) = z from hf₀]
    exact (F.analytic i _ hz).differentiableAt) hf.differentiableAt,
    show f (F.onChart i z) = z from hf₀, fderiv_id] at hd
  exact fun v => ⟨fderiv ℂ f (F.onChart i z) v, DFunLike.congr_fun hd v⟩

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
