import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceCompact

/-! Label orientations and finite deck words across varying zero sets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped MatrixGroups Pointwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCollar (diagonal_val)

local notation "q" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)
local notation "D" => WP.Geometry.HyperbolicModel.Axial.diagonal

open WP.V5.Local.Joint WP.V5.GenuineChildCut WP.V5.Local.Statements
open WP.V5.Spectral.PantsConjugacyProof
open scoped UpperHalfPlane

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {L : X → Fin n → ℝ} {N : Y → Fin n → ℝ}


private def baseline (P : PeripheralSystem R.val n) : FN.MarkedRepresentation P := by
  let ρ : Representation R := ⟨(Deck R.val).subtype⟩
  have h : ρ.hom.range = Deck R.val := Subgroup.range_subtype _
  let hd : DiscreteTopology ρ.hom.range := h.symm ▸ R.val.property.1
  let ht : WP.V5.Local.TorsionFree ρ.hom.range := h.symm ▸ R.val.property.2
  have he : representationImage R ρ hd ht = R.val := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact congrArg SetLike.coe h
  exact ⟨ρ,Subgroup.subtype_injective _,hd,ht,he.symm ▸ R.property,fun _ => Iff.rfl,
    ⟨Homeomorph.refl ℍ,isotopicToIdentity_refl,fun _ _ => rfl⟩⟩

theorem peripheral {T : Fin n → ℝ} {E : ReferencePants R P g}
    (F : FN.ClassicalFNCoordinates E) (i : Fin n) (hp : PositiveParabolicPSL (P.generator i))
    (ρ : BorderedWP.MarkedRepresentation P T) (h : 0 < T i ∨ T = 0) :
    Good (ρ.val.hom (P.generator i)) ∧
      (IsAxial (ρ.val.hom (P.generator i)) → physicalLength (ρ.val.hom (P.generator i)) = T i) := by
  rcases h with h|rfl
  · exact ⟨Or.inl (ρ.property.boundary_axial i h),fun _ => ρ.property.boundary_length i h⟩
  let s : FN.MarkedRepresentation P :=
    ⟨ρ.val,(BorderedWP.actual_zero_mixedAdmissible_iff P _).mp ρ.property⟩
  have hp' := actual_positive_peripheral_orientation_on_marked_FN F (baseline P) i hp s
  have hc : IsParabolicPSL (ρ.val.hom (P.generator i)) :=
    (ρ.property.cusps _).mpr ⟨i,1,1,rfl,by norm_num,by simp⟩
  refine ⟨Or.inr ⟨hc,hp'⟩,fun ha => False.elim ?_⟩
  have hn (a : PSL2) (hx : IsParabolicPSL a) (hy : IsAxial a) : False := by
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective a
    have ht := ((isParabolicPSL_iff_originalAbsoluteTrace _).mp hx).2
    rw [originalAbsoluteTrace_project] at ht
    exact ((isAxial_mk_iff A).mp hy).ne ht.symm
  exact hn _ hc ha

theorem finite_words [CompactSpace X] (ρ : ∀ x, BorderedWP.MarkedRepresentation P (L x))
    (hρ : Continuous (fun x => (ρ x).val)) (hL : Continuous L)
    (K : Set PSL2) (hK : IsCompact K) :
    {w : Deck R.val | ∃ x ∈ (univ : Set X), (ρ x).val.hom w ∈ K}.Finite :=
  actual_fricke_family_finite_compact_words_of_local ρ _ K isCompact_univ
    (fun x _ => actual_fricke_family_locally_finite_compact_words_of_geometric_limit ρ hρ x K hK
      (fun f _ hf => fricke_family_geometric_limit_eq_actual_range ρ hρ hL f id x hf))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
