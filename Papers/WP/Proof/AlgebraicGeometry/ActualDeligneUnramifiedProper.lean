import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneUnramifiedLocus
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Finite reduced fibres form an open condition for proper morphisms.
The statement allows an arbitrary model of each Cartesian square. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {X Y Z : Scheme.{0}} {ι : Type}

namespace Openness

def good (f : X ⟶ Y) := (f '' (locus f)ᶜ)ᶜ

theorem isOpen_good (f : X ⟶ Y) [IsProper f] : IsOpen (good f) :=
  (f.isClosedMap _ (isOpen_locus f).isClosed_compl).isOpen_compl

variable {R K : Type} [CommRing R] [Field K]

theorem good_iff [IsAlgClosed K] {f : X ⟶ pt R} [IsProper f] {z : pt K ⟶ pt R}
    {i : Y ⟶ X} {q : Y ⟶ pt K} (h : IsPullback i q f z) :
    z (IsLocalRing.closedPoint K) ∈ good f ↔ Finite ↥Y ∧ IsReduced Y := by
  let _ : IsProper q := MorphismProperty.of_isPullback (P := @IsProper) h inferInstance
  constructor
  · intro hg
    let _ : CompactSpace ↥Y := QuasiCompact.compactSpace_of_compactSpace q
    have : FormallyUnramified q := by
      apply under h
      rintro x ⟨y,hy⟩
      by_contra hx
      exact hg ⟨x,hx,hy.symm.trans (congrArg z (Subsingleton.elim _ _))⟩
    exact to_finite q
  · rintro ⟨hf,hr⟩
    let _ := of_finite q
    have : FormallyUnramified (pullback.snd f z) := by
      rw [← h.isoPullback_inv_snd]
      exact comp _ _
    rintro ⟨x,hx,he⟩
    exact hx (over f z x ⟨_,he.symm⟩)

theorem basic (z : pt K ⟶ pt R) (a : R) :
    z (IsLocalRing.closedPoint K) ∈ PrimeSpectrum.basicOpen a ↔ (Spec.preimage z).hom a ≠ 0 := by
  have h := Spec.map_preimage z
  conv_lhs => rw [← h]
  change (Spec.preimage z).hom a ∉ IsLocalRing.maximalIdeal K ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

theorem principal {U : Set (pt R)} (hu : IsOpen U) (z : pt K ⟶ pt R)
    (hz : z (IsLocalRing.closedPoint K) ∈ U) :
    ∃ a : R, (Spec.preimage z).hom a ≠ 0 ∧
      ∀ y : pt K ⟶ pt R, (Spec.preimage y).hom a ≠ 0 → y (IsLocalRing.closedPoint K) ∈ U := by
  obtain ⟨_,⟨a,rfl⟩,ha,hb⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hu _ hz
  exact ⟨a,(basic z a).mp ha,fun y hy => hb ((basic y a).mpr hy)⟩

end Openness

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
