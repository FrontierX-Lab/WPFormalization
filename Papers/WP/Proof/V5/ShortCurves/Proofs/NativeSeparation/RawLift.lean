import Papers.WP.Proof.V5.ShortCurves.Proofs.CollarLifted.NativeDiscrete
import Papers.WP.Proof.V5.ShortCurves.Proofs.CollarExcursions.DeckTrace
import Mathlib

/-! The full SL inverse image is used only as a discrete trace-bound group.
It contains the center and is NEVER asserted to act freely. The source deck
isometry group and its canonical effective PSL preimage remain the actual ones. -/
noncomputable section
universe u
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.NativeSeparation
open WP.External.HyperbolicPacking WP.V5.Local.Joint Set

/-- Literal full SL inverse image of the original effective source group. -/
def sourceSLLift (S : QuotientSurface.{u}) : Subgroup SL(2, ℝ) :=
  (sourceDeck S).comap (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))

lemma sourceSLLift_matrix_representation (S : QuotientSurface.{u})
    (M : SL(2, ℝ)) (hM : M ∈ sourceSLLift S) :
    ∃ δ : S.Γ, ∀ z : ℍ, δ.val z = M • z := by
  exact ⟨sourceDeckHom S ⟨QuotientGroup.mk M,hM⟩,fun _ => rfl⟩

lemma matrix_representation_mem_sourceSLLift (S : QuotientSurface.{u}) (δ : S.Γ)
    (M : SL(2, ℝ)) (hM : ∀ z : ℍ, δ.val z = M • z) : M ∈ sourceSLLift S := by
  change pslToIsometryHom (QuotientGroup.mk M : WP.V5.Local.PSL2) ∈ S.Γ
  have he : pslToIsometryHom (QuotientGroup.mk M : WP.V5.Local.PSL2)=δ.val := by
    apply IsometryEquiv.ext
    intro z
    exact (hM z).symm
  rw [he]
  exact δ.property

lemma sourceSLLift_trace_gap (S : QuotientSurface.{u})
    (M : SL(2, ℝ)) (hM : M ∈ sourceSLLift S) : 2 ≤ |Matrix.trace M.val| := by
  obtain ⟨δ,hδ⟩ := sourceSLLift_matrix_representation S M hM
  exact WP.V5.Stage1.CollarExcursions.actual_deck_matrix_trace_gap S δ M hδ

lemma finite_SL2_center : Finite (Subgroup.center SL(2, ℝ)) := by
  have e : Subgroup.center SL(2, ℝ) ≃ rootsOfUnity 2 ℝ := by
    simpa only [Fintype.card_fin] using
      (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (0 : Fin 2)).toEquiv
  exact Finite.of_injective e e.injective

/-- The central ±I ambiguity causes no discreteness problem. The kernel is
finite, while the actual effective source group is already proved discrete. -/
theorem sourceSLLift_discrete (S : QuotientSurface.{u}) :
    DiscreteTopology (sourceSLLift S) := by
  classical
  let : DiscreteTopology (sourceDeck S) := WP.V5.Stage1.CollarLifted.actual_sourceDeck_discrete S
  let : Finite (Subgroup.center SL(2, ℝ)) := finite_SL2_center
  let q : sourceSLLift S → sourceDeck S := fun M => ⟨QuotientGroup.mk M.val,M.property⟩
  have hq : Continuous q := by
    apply Continuous.subtype_mk
    exact QuotientGroup.continuous_mk.comp continuous_subtype_val
  let U : Set (sourceSLLift S) := {M | q M=1}
  have hU : IsOpen U := (isOpen_discrete ({1} : Set (sourceDeck S))).preimage hq
  let f : U → Subgroup.center SL(2, ℝ) := fun M => ⟨M.val.val,by
    have he : (QuotientGroup.mk M.val.val : WP.V5.Local.PSL2)=1 :=
      congrArg Subtype.val M.property
    exact (QuotientGroup.eq_one_iff _).mp he⟩
  have hf : Function.Injective f := by
    intro M N he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun A : Subgroup.center SL(2, ℝ) => A.val) he
  let : Finite U := Finite.of_injective f hf
  have hfin : U.Finite := Set.toFinite U
  have h1 : (1 : sourceSLLift S) ∈ U := rfl
  have heq : U \ (U \ {1}) = {1} := by
    ext M
    simp only [mem_sdiff,mem_singleton_iff]
    constructor
    · rintro ⟨hM,hnot⟩
      by_contra hne
      exact hnot ⟨hM,hne⟩
    · rintro rfl
      exact ⟨h1,by simp⟩
  have hpoint := hU.sdiff (hfin.sdiff (t := {1})).isClosed
  rw [heq] at hpoint
  exact discreteTopology_of_isOpen_singleton_one hpoint

lemma center_le_sourceSLLift (S : QuotientSurface.{u}) :
    Subgroup.center SL(2, ℝ) ≤ sourceSLLift S := by
  intro M hM
  change (QuotientGroup.mk M : WP.V5.Local.PSL2) ∈ sourceDeck S
  rw [(QuotientGroup.eq_one_iff _).mpr hM]
  exact (sourceDeck S).one_mem

lemma neg_one_mem_sourceSLLift (S : QuotientSurface.{u}) : (-1 : SL(2, ℝ)) ∈ sourceSLLift S := by
  apply center_le_sourceSLLift S
  apply Subgroup.mem_center_iff.mpr
  intro M
  simp only [mul_neg,neg_mul,mul_one,one_mul]

/-- This exact inverse image really is not a free SL action. Its correct
usable properties above are discreteness and the trace gap. -/
theorem sourceSLLift_not_free (S : QuotientSurface.{u}) :
    ¬IsCancelSMul (sourceSLLift S) ℍ := by
  intro hfree
  let : IsCancelSMul (sourceSLLift S) ℍ := hfree
  let a : sourceSLLift S := ⟨-1,neg_one_mem_sourceSLLift S⟩
  have hfix : a • UpperHalfPlane.I = UpperHalfPlane.I := by
    change (-1 : SL(2, ℝ)) • UpperHalfPlane.I = UpperHalfPlane.I
    rw [WP.Geometry.HyperbolicModel.Axial.neg_smul,one_smul]
  have ha : a=1 := IsCancelSMul.eq_one_of_smul hfix
  have he : (-1 : SL(2, ℝ))=1 := congrArg Subtype.val ha
  have hentry := congrArg (fun M : SL(2, ℝ) => M 0 0) he
  norm_num at hentry

end WP.V5.Stage1.NativeSeparation
