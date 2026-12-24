import Papers.WP.Proof.AlgebraicGeometry.ActualStableFreshMarkChart

/-! Configuration schemes classifying smooth stable marked curves of genus zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

namespace FreshMark

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {S T : Scheme.{0}} {g n : ℕ} (p : S ⟶ ground)
    (F : StableMarkedCurveFamily S g n) (q : T ⟶ ground)
    (G : StableMarkedCurveFamily T g n)

/-- Every smooth test family has a unique Cartesian map to the given marked curve,
including both the parameter and the comparison on total spaces. -/
def ClassifiesSmooth : Prop :=
  ∀ {B : Scheme.{0}} (r : B ⟶ ground) (H : StableMarkedCurveFamily B g n),
    SmoothOfRelativeDimension 1 H.prestable.projection →
    ∃! x : (B ⟶ S) × (H.prestable.curve ⟶ F.prestable.curve),
      x.1 ≫ p = r ∧ IsPullback x.2 H.prestable.projection F.prestable.projection x.1 ∧
        ∀ i, H.prestable.marks i ≫ x.2 = x.1 ≫ F.prestable.marks i

variable {F G} {b : T ⟶ S} {a : G.prestable.curve ⟶ F.prestable.curve}

/-- The marked isomorphism specified by a Cartesian marked comparison. -/
def toMarkedIso (hc : IsPullback a G.prestable.projection F.prestable.projection b)
    (hm : ∀ i, G.prestable.marks i ≫ a = b ≫ F.prestable.marks i) :
    G ⟶ cartesianStableFamily F b := by
  refine ⟨hc.isoPullback, hc.isoPullback_hom_snd, fun i => ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, hc.isoPullback_hom_fst, hm]
    exact (cartesianMarks_fst _ _ _ F.prestable.section_eq _).symm
  · rw [Category.assoc, hc.isoPullback_hom_snd, G.prestable.section_eq]
    exact (cartesianMarks_snd _ _ _ F.prestable.section_eq _).symm

/-- A comparison with the original pullback gives a Cartesian map preserving each mark. -/
theorem ofMarkedIso (z : G ⟶ cartesianStableFamily F b) :
    IsPullback (z.iso.hom ≫ pullback.fst F.prestable.projection b)
      G.prestable.projection F.prestable.projection b ∧
    ∀ i, G.prestable.marks i ≫ z.iso.hom ≫ pullback.fst F.prestable.projection b =
      b ≫ F.prestable.marks i := by
  refine ⟨IsPullback.of_iso_pullback ⟨?_⟩ z.iso rfl z.hom_over, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (fun c => c ≫ b) z.hom_over
  · intro i
    rw [← Category.assoc, z.marks]
    exact cartesianMarks_fst _ _ _ F.prestable.section_eq _

/-- Old mark images in a Cartesian comparison are exactly inverse images as sets,
including over residue fields where the underlying fibre product need not be a product. -/
theorem preimage_marks (hc : IsPullback a G.prestable.projection F.prestable.projection b)
    (hm : ∀ i, G.prestable.marks i ≫ a = b ≫ F.prestable.marks i) (i : Fin n) :
    Set.range (G.prestable.marks i) = a ⁻¹' Set.range (F.prestable.marks i) := by
  have h : IsPullback (G.prestable.marks i ≫ G.prestable.projection) b b
      (F.prestable.marks i ≫ F.prestable.projection) := by
    rw [G.prestable.section_eq, F.prestable.section_eq]
    exact IsPullback.id_horiz b
  have k := h.of_right (hm i) hc.flip
  simpa only [Set.preimage_univ, Set.image_univ] using
    Scheme.image_preimage_eq_of_isPullback k.flip (Set.univ : Set S)

/-- The original three-pointed projective line is the initial configuration. -/
theorem trinion_classifies : ClassifiesSmooth (𝟙 ground) actualStableTrinionChart := by
  intro B r H _
  let t := actualStableTrinion_isTerminal r
  let C := cartesianStableFamily actualStableTrinionChart r
  let z : H ⟶ C := t.from H ≫ inv (t.from C)
  obtain ⟨hc, hm⟩ := ofMarkedIso (F := actualStableTrinionChart) (b := r) z
  refine ⟨⟨r, _⟩, ⟨Category.comp_id _, hc, hm⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨hr, hv, hs⟩
  change u ≫ 𝟙 ground = r at hr
  rw [Category.comp_id] at hr
  subst u
  let w : H ⟶ C := toMarkedIso (F := actualStableTrinionChart) (G := H) hv hs
  have hw : w = z := (cancel_mono (t.from C)).mp (t.hom_ext _ _)
  apply Prod.ext
  · rfl
  change v = z.iso.hom ≫ _
  rw [← hw]
  exact hv.isoPullback_hom_fst.symm

end FreshMark

end WP.AlgebraicGeometry.MarkedCurves
