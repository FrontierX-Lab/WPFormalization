import Papers.WP.Proof.Local.BorderedSource.ReferenceLoopEssential

/-! The actual older reference is exactly the plane with the literal
finite cusp marks deleted. Every plane homeomorphism fixing those
marks restricts to this same quotient. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.ConformalWitness.CuspDiskFamily

variable {R : CofiniteSurfaceGroup} {k : ℕ} (P : PeripheralSystem R.val (k+1))
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
local notation "Old" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "Q" => FilledPoint l.group
local notation "e" => peripheralCuspClassEquiv R.val l P
local notation "root" => newPoint l.group (e (Fin.last k))
local notation "T" => {p : Q // p ≠ root}

theorem reference_old_plane_range (E : T ≃ₜ ℂ) :
    range (fun x : Old => E (oldInPlane P l x)) = (range (fun i : Fin k => E (labelInPlane P l i)))ᶜ := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩ ⟨i,he⟩
    have hh := congrArg Subtype.val (E.injective he)
    change Sum.inr _ = Sum.inl _ at hh
    cases hh
  · intro hz
    cases he : (E.symm z).val with
    | inl x =>
      refine ⟨x,?_⟩
      have hx : oldInPlane P l x = E.symm z := Subtype.ext he.symm
      change E (oldInPlane P l x) = z
      rw [hx,E.apply_symm_apply]
    | inr c =>
      obtain ⟨a,ha⟩ := (peripheralCuspClassEquiv R.val l P).surjective c
      revert ha
      refine Fin.lastCases ?_ (fun i => ?_) a
      · intro hr
        exact False.elim ((E.symm z).property (he.trans (congrArg (newPoint l.group) hr.symm)))
      · intro hi
        apply False.elim
        apply hz
        refine ⟨i,?_⟩
        have hI : labelInPlane P l i = E.symm z := Subtype.ext (by
          change newPoint l.group (e i.castSucc) = _
          rw [hi]
          exact he.symm)
        change E (labelInPlane P l i) = z
        rw [hI,E.apply_symm_apply]

/-- The actual projection to the punctured plane with its genuine
homeomorphism onto exactly the original deleted labels. -/
def actual_reference_punctured_plane (E : T ≃ₜ ℂ) :
    Old ≃ₜ {z : ℂ // z ∉ range (fun i : Fin k => E (labelInPlane P l i))} := by
  have hOld : IsEmbedding (oldInPlane P l) :=
    (IsEmbedding.subtypeVal.of_comp_iff).mp (oldPoint_isOpenEmbedding l.group).isEmbedding
  exact ((E.isEmbedding.comp hOld).toHomeomorph).trans (Homeomorph.setCongr (reference_old_plane_range P l E))

@[simp] theorem actual_reference_punctured_plane_val (E : T ≃ₜ ℂ) (x : Old) :
    (actual_reference_punctured_plane P l E x).val = E (oldInPlane P l x) := rfl

/-- Restrict an actual global plane re-marking that fixes each original
finite cusp mark to the genuine reference quotient. -/
def marked_plane_old_homeomorph (E : T ≃ₜ ℂ) (A : ℂ ≃ₜ ℂ)
    (hA : ∀ i : Fin k, A (E (labelInPlane P l i)) = E (labelInPlane P l i)) :
    Old ≃ₜ Old := by
  let B : {z : ℂ // z ∉ range (fun i : Fin k => E (labelInPlane P l i))} ≃ₜ
      {z : ℂ // z ∉ range (fun i : Fin k => E (labelInPlane P l i))} := A.subtype (fun z =>
    not_congr (show z ∈ range (fun i : Fin k => E (labelInPlane P l i)) ↔
        A z ∈ range (fun i : Fin k => E (labelInPlane P l i)) from
      ⟨by rintro ⟨i,rfl⟩; exact ⟨i,(hA i).symm⟩,
        by rintro ⟨i,hi⟩; exact ⟨i,A.injective ((hA i).trans hi)⟩⟩))
  let F := actual_reference_punctured_plane P l E
  exact F.trans (B.trans F.symm)

@[simp] theorem marked_plane_old_homeomorph_read (E : T ≃ₜ ℂ) (A : ℂ ≃ₜ ℂ)
    (hA : ∀ i : Fin k, A (E (labelInPlane P l i)) = E (labelInPlane P l i)) (x : Old) :
    E (oldInPlane P l (marked_plane_old_homeomorph P l E A hA x)) = A (E (oldInPlane P l x)) := by
  let F := actual_reference_punctured_plane P l E
  let B : {z : ℂ // z ∉ range (fun i : Fin k => E (labelInPlane P l i))} ≃ₜ
      {z : ℂ // z ∉ range (fun i : Fin k => E (labelInPlane P l i))} := A.subtype (fun z =>
    not_congr (show z ∈ range (fun i : Fin k => E (labelInPlane P l i)) ↔
        A z ∈ range (fun i : Fin k => E (labelInPlane P l i)) from
      ⟨by rintro ⟨i,rfl⟩; exact ⟨i,(hA i).symm⟩,
        by rintro ⟨i,hi⟩; exact ⟨i,A.injective ((hA i).trans hi)⟩⟩))
  change (F (F.symm (B (F x)))).val = _
  rw [F.apply_symm_apply]
  rfl

end WP.V5.Local.BorderedSource
