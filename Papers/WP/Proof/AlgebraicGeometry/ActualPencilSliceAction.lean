import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceExists
import Papers.WP.Proof.AlgebraicGeometry.ActualStableChartExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualLocalArtinEtale

/-! The action of the universal self-comparison on any marked comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

local notation "K" => Spec (CommRingCat.of ℂ)

variable {T S R V W U A : Scheme.{0}} {g n : ℕ} {q : T ⟶ K} {p : S ⟶ K} {r : R ⟶ K}
    {G : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}
    {H : StableMarkedCurveFamily R g n}

variable (B : MarkedChartSpan q p G F V) (P : MarkedChartSpan p r F H U)
    (C : MarkedChartSpan q r G H W) (u : V ⟶ U) (hu : u ≫ P.left = B.right)

def link : B.curve ⟶ P.curve :=
  P.leftCart.lift B.toRight (B.projection ≫ u)
    (by rw [B.rightCart.w, Category.assoc, hu])

theorem link_proj : link B P u hu ≫ P.projection = B.projection ≫ u :=
  P.leftCart.lift_snd _ _ _

theorem link_left : link B P u hu ≫ P.toLeft = B.toRight :=
  P.leftCart.lift_fst _ _ _

theorem link_cart : IsPullback (link B P u hu) B.projection P.projection u := by
  apply IsPullback.of_right _ (link_proj B P u hu) P.leftCart
  rw [link_left, hu]
  exact B.rightCart

theorem link_marks (i : Fin n) : B.marks i ≫ link B P u hu = u ≫ P.marks i := by
  apply P.leftCart.hom_ext
  · rw [Category.assoc, link_left, B.rightMarks, Category.assoc, P.leftMarks,
      ← Category.assoc, hu]
  rw [Category.assoc, link_proj, ← Category.assoc, B.section_eq, Category.id_comp,
    Category.assoc, P.section_eq, Category.comp_id]

/-- Compose two marked arrows on the same source curve. -/
def act : MarkedChartSpan q r G H V where
  curve := B.curve
  projection := B.projection
  marks := B.marks
  section_eq := B.section_eq
  left := B.left
  right := u ≫ P.right
  comm := by rw [B.comm, Category.assoc, ← P.comm, ← Category.assoc, hu]
  toLeft := B.toLeft
  toRight := link B P u hu ≫ P.toRight
  leftCart := B.leftCart
  rightCart := (link_cart B P u hu).paste_horiz P.rightCart
  leftMarks := B.leftMarks
  rightMarks i := by
    rw [← Category.assoc, link_marks, Category.assoc, P.rightMarks, Category.assoc]

/-- Computing the adjusted comparison and recovering the adjusting arrow
are inverse operations, even for curves with nontrivial stabilizers. -/
theorem act_inverse (v : V ⟶ W) (hv : (act B P u hu).Factors C v) :
    (act B.flip C v hv.1).Factors P u := by
  obtain ⟨hl, hr, z, hz, hz₁, hz₂⟩ := hv
  refine ⟨hu, hr.symm, link B P u hu, link_proj _ _ _ _, link_left _ _ _ _, ?_⟩
  have e : z = link B.flip C v hl := by
    apply C.leftCart.hom_ext
    · exact hz₁.trans (link_left B.flip C v hl).symm
    exact hz.trans (link_proj B.flip C v hl).symm
  exact hz₂.symm.trans (congrArg (· ≫ C.toRight) e)

theorem act_restrict {E : MarkedChartSpan q p G F A} {i : A ⟶ V}
    (h : E.Factors B i) :
    (act E P (i ≫ u) (by rw [Category.assoc, hu, h.2.1])).Factors (act B P u hu) i := by
  obtain ⟨hl, hr, z, hz, hz₁, hz₂⟩ := h
  refine ⟨hl, (Category.assoc _ _ _).symm, z, hz, hz₁, ?_⟩
  have e : z ≫ link B P u hu = link E P (i ≫ u) (by rw [Category.assoc, hu, hr]) := by
    apply P.leftCart.hom_ext
    · rw [Category.assoc, link_left, hz₂, link_left]
    rw [Category.assoc, link_proj, ← Category.assoc, hz, Category.assoc, link_proj]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ P.toRight) e)

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
