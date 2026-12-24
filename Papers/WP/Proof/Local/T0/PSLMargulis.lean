import Papers.WP.Proof.Local.T0.PSLPositiveFrame
import Papers.WP.Proof.Geometry.SmallDisplacementCommute

/-! The explicit half-unit Margulis bound for the original PSL action.
The full preimage may contain both central signs. Its discreteness and
nonelliptic trace condition suffice for the real matrix proof. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.RootedHolonomy

open PositiveFrame WP.V5.Spectral.ActualCuspCountProof

private theorem fullPreimage_discrete (Γ : Subgroup G) [DiscreteTopology Γ] :
    DiscreteTopology (Γ.comap (project : SL(2, ℝ) →* G)) := by
  let Δ := Γ.comap (project : SL(2, ℝ) →* G)
  let p (A : Δ) : Γ := ⟨project A, A.property⟩
  have hp : Continuous p := by
    apply Continuous.subtype_mk
    exact QuotientGroup.continuous_mk.comp continuous_subtype_val
  have hNegMem : (-1 : SL(2, ℝ)) ∈ Δ := by
    change project (-1 : SL(2, ℝ)) ∈ Γ
    rw [project_neg, map_one]
    exact Γ.one_mem
  let n : Δ := ⟨-1,hNegMem⟩
  have hn : n ≠ 1 := by
    intro he
    have hh := congrArg (fun x : Δ => (x : SL(2, ℝ)) 0 0) he
    change -(1 : ℝ) = 1 at hh
    norm_num at hh
  have hSet : p ⁻¹' ({1} : Set Γ) \ {n} = {1} := by
    ext A
    simp only [mem_sdiff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨hEq,hNot⟩
      have hProj : project A = project (1 : SL(2, ℝ)) := by
        rw [map_one]
        exact congrArg (fun a : Γ => (a : G)) hEq
      rcases sl_mk_eq_sign A 1 hProj with hA | hA
      · exact Subtype.ext hA
      · exact (hNot (Subtype.ext hA)).elim
    · rintro rfl
      exact ⟨Subtype.ext (map_one project), hn.symm⟩
  apply discreteTopology_of_isOpen_singleton_one (G := Δ)
  rw [← hSet]
  exact ((isOpen_discrete _).preimage hp).sdiff isClosed_singleton

/-- Two actual small movers in the same free discrete PSL group commute.
The constant is the explicit half-unit constant of the real matrix proof. -/
theorem commute_of_small_psl_displacement (Γ : Subgroup G)
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (a b : G)
    (ha : a ∈ Γ) (hb : b ∈ Γ) (z : ℍ)
    (hda : dist z (a • z) < 1/2) (hdb : dist z (b • z) < 1/2) : Commute a b := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨B,rfl⟩ := QuotientGroup.mk_surjective b
  let Δ := Γ.comap (project : SL(2, ℝ) →* G)
  let : DiscreteTopology Δ := fullPreimage_discrete Γ
  have hTrace (C : SL(2, ℝ)) (hC : C ∈ Δ) : 2 ≤ |Matrix.trace C.val| :=
    abs_trace_ge_two_of_free Γ C hC
  exact (WP.Geometry.HyperbolicMargulis.commute_of_small_displacement_of_nonelliptic
    Δ hTrace A B ha hb z hda hdb).map project

end WP.V5.RootedHolonomy
