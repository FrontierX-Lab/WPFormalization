import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLogarithmicChart
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedAtlasPieces

/-! Simultaneous determinant and cotangent frames on actual étale coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
variable {S W : Scheme.{0}} {g n d r : ℕ}


variable {F G H : StableMarkedCurveFamily S g n}

open ComplexEtale
open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence
local notation "ground" => Spec (CommRingCat.of ℂ)

theorem simultaneous (p : S ⟶ ground) [SmoothOfRelativeDimension d p]
    (F : StableMarkedCurveFamily S g n) (hr : 2 < 2 * g + n)
    {s : Point S} (hs : s ≫ p = 𝟙 _) :
    ∃ C : FramedChart p F d s, Nonempty (TripleFrame (cartesianStableFamily F C.j)) := by
  obtain ⟨U, hU, hx, ⟨u⟩⟩ := exists_simultaneous_marked_frames F (s (IsLocalRing.closedPoint ℂ))
  obtain ⟨v, hv⟩ := lift_affine_open (s := s) hU hx
  let _ : Algebra ℂ Γ(S, U) := (Spec.preimage (hU.fromSpec ≫ p)).hom.toAlgebra
  obtain ⟨W,j,hj,z,hz,⟨b⟩⟩ :=
    near_complex (R := Γ(S, U)) (cartesianStableFamily F hU.fromSpec) hr v
  let _ : SmoothOfRelativeDimension d ((j ≫ hU.fromSpec) ≫ p) :=
    HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension d)
      (j ≫ hU.fromSpec) p inferInstance
  obtain ⟨B, hB, k, hk, π, hπ, w, hw, he⟩ :=
    smooth_coordinate (d := d) ((j ≫ hU.fromSpec) ≫ p) z
  have hc : w ≫ (k ≫ j) ≫ hU.fromSpec = s := by
    rw [← Category.assoc, ← Category.assoc, hw, hz, hv]
  have hs' : w ≫ ((k ≫ j) ≫ hU.fromSpec) ≫ p = 𝟙 _ := by
    rw [← Category.assoc, hc, hs]
  have hπ' : π ≫ scalar d = ((k ≫ j) ≫ hU.fromSpec) ≫ p := by
    rw [he]
    simp only [Category.assoc]
  obtain ⟨C, _, hC, hC'⟩ := LocalChart.exists_at hπ' hs'
  refine ⟨⟨B, hB, (k ≫ j) ≫ hU.fromSpec, inferInstance, C, C.read w, hC,
    by rw [hC', hc], ?_⟩, ⟨?_⟩⟩
  · intro i
    let _ := stableMarkedCotangent_baseChangeMap_isIso F hU.fromSpec i
    let _ := stableMarkedCotangent_baseChangeMap_isIso F ((k ≫ j) ≫ hU.fromSpec) i
    exact framePullback (k ≫ j) (u i ≪≫ (asIso
      (stableMarkedCotangent_baseChangeMap F hU.fromSpec i)).symm) ≪≫
      (Scheme.Modules.pullbackComp (k ≫ j) hU.fromSpec).app (markedCotangent F i) ≪≫
      asIso (stableMarkedCotangent_baseChangeMap F ((k ≫ j) ≫ hU.fromSpec) i)
  · exact (b.restrict k).move ((cartesianStableFamilyComposition hU.fromSpec (k ≫ j)).app F)

theorem simultaneous_pieces {ι : Type} (Y : ι → Family g n)
    (d : ℕ) [∀ i, SmoothOfRelativeDimension d (Y i).ground] (hr : 2 < 2 * g + n) :
    ∃ P : Pieces Y d, ∀ i, Nonempty (TripleFrame (P.family i).family) := by
  choose P hP using fun i : Index Y =>
    simultaneous (d := d) (Y i.1).ground (Y i.1).family hr i.2.property
  exact ⟨P,hP⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne
