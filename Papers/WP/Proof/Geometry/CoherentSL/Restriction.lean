import Papers.WP.Proof.Geometry.CoherentSL.Lift

noncomputable section
open scoped MatrixGroups UpperHalfPlane
namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local Set

/-- The coherent homomorphism determined by the ORIGINAL chosen lift. -/
def homOfLift (Γ : Subgroup PSL2) (l : SL2Lift Γ) : Γ →* SL(2, ℝ) :=
  l.group.subtype.comp l.equivalence.symm.toMonoidHom

lemma homOfLift_projects (Γ : Subgroup PSL2) (l : SL2Lift Γ) (a : Γ) :
    (QuotientGroup.mk (homOfLift Γ l a) : PSL2)=(a : PSL2) := by
  change (QuotientGroup.mk ((l.equivalence.symm a : l.group) : SL(2, ℝ)) : PSL2)=(a : PSL2)
  rw [l.projects,MulEquiv.apply_symm_apply]

/-- Subgroups inherit this SAME coherent lift, with the SAME real matrices
and their peripheral signs; no second independent lift is selected. -/
def restrictLift {Γ : Subgroup PSL2} (l : SL2Lift Γ) (H : Subgroup PSL2) (hH : H ≤ Γ) :
    SL2Lift H :=
  liftFromHom H ((homOfLift Γ l).comp (Subgroup.inclusion hH))
    (fun a => homOfLift_projects Γ l (Subgroup.inclusion hH a))

theorem restrictLift_group_le {Γ : Subgroup PSL2} (l : SL2Lift Γ)
    (H : Subgroup PSL2) (hH : H ≤ Γ) : (restrictLift l H hH).group ≤ l.group := by
  rintro M ⟨a,rfl⟩
  exact (l.equivalence.symm (Subgroup.inclusion hH a)).property

/-- The subgroup inclusion and the two native PSL identifications commute
on actual elements, retaining original labels, powers and group products. -/
theorem restrictLift_equivalence_commutes {Γ : Subgroup PSL2} (l : SL2Lift Γ)
    (H : Subgroup PSL2) (hH : H ≤ Γ) (a : (restrictLift l H hH).group) :
    l.equivalence (Subgroup.inclusion (restrictLift_group_le l H hH) a)=
      Subgroup.inclusion hH ((restrictLift l H hH).equivalence a) := by
  apply Subtype.ext
  change (l.equivalence (Subgroup.inclusion (restrictLift_group_le l H hH) a) : PSL2)=
    ((restrictLift l H hH).equivalence a : PSL2)
  rw [←l.projects,←(restrictLift l H hH).projects]
  rfl

/-- The restricted group has exactly the actual original subgroup action. -/
theorem restrictLift_action {Γ : Subgroup PSL2} (l : SL2Lift Γ)
    (H : Subgroup PSL2) (hH : H ≤ Γ) (a : (restrictLift l H hH).group) (z : UpperHalfPlane) :
    ((restrictLift l H hH).equivalence a : PSL2) • z=(a : SL(2, ℝ)) • z :=
  lift_action H (restrictLift l H hH) a z

/-- Ambient primitivity of both hyperbolic and parabolic native elements
is preserved exactly, with identity and all proper powers excluded. -/
theorem primitiveIn_iff (Γ : Subgroup PSL2) (l : SL2Lift Γ) (a : l.group) :
    IsPrimitiveIn Γ (l.equivalence a : PSL2) ↔
      a ≠ 1 ∧ ∀ b : l.group, ∀ m : ℕ, 2 ≤ m → b^m ≠ a := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro he
      apply h.2.1
      rw [he,map_one]
      rfl
    · intro b m hm he
      apply h.2.2 (l.equivalence b) (l.equivalence b).property m hm
      have he' : (l.equivalence b)^m=l.equivalence a := by rw [←map_pow,he]
      exact congrArg Subtype.val he'
  · rintro ⟨hne,hprim⟩
    refine ⟨(l.equivalence a).property,?_,?_⟩
    · intro he
      apply hne
      apply l.equivalence.injective
      simpa only [map_one] using (Subtype.ext he : l.equivalence a=1)
    · intro b hb m hm he
      apply hprim (l.equivalence.symm ⟨b,hb⟩) m hm
      apply l.equivalence.injective
      rw [map_pow,MulEquiv.apply_symm_apply]
      exact Subtype.ext he

end WP.V5.Stage1.CoherentLift
