import Papers.WP.Proof.Spectral.Joint.RankedLowSource

/-! Exact eigenspaces of the actual Laplacian in the finite ranked family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualLowFamily

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- The modes of the given energy span the entire corresponding eigenspace. -/
theorem mem_mode_span {ell : ℝ} (hp : 0 < ell) (hlt : ell < 1 / 4)
    {x : ActualPDE.L2Space Γ} (hx : x ∈ eigenspace (ActualOperator.laplacian Γ hG) ell) :
    x ∈ Submodule.span ℂ (Set.range (fun i :
      {i : FullIndex Γ hG // modeEnergy Γ hG (1 / 4) i = ell} =>
      modeVector Γ hG (1 / 4) i.val)) := by
  by_cases hzero : x = 0
  · rw [hzero]
    exact Submodule.zero_mem _
  have he : IsEigenvalue (ActualOperator.laplacian Γ hG) ell := by
    intro hbot
    rw [hbot] at hx
    exact hzero hx
  let e : ↥(energySet Γ hG (1 / 4)) :=
    ⟨⟨ell, hp.le, hlt⟩, (mem_energySet Γ hG _ _).mpr ⟨hp, hlt.le, he⟩⟩
  let b := modeBasis Γ hG (1 / 4) e
  let v : modeSpace Γ hG (1 / 4) e := ⟨x, hx⟩
  let T := (modeSpace Γ hG (1 / 4) e).subtype
  have hsum := congrArg T (b.sum_repr v)
  rw [map_sum] at hsum
  change T v ∈ _
  rw [← hsum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨⟨⟨e, j⟩, rfl⟩, rfl⟩

end WP.V5.Spectral.ActualLowFamily

namespace WP.V5.Task2.CriticalMoving.Wrappers

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral.ActualLowFamily

universe u v w

/-- Each sublevel set is a subset of the finite set of assigned ranks. -/
theorem rankedSourceValue_finite {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc}
    (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)
    (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) (t : ℝ) :
    {j : ℕ | ∃ ℓ : ℝ, rankedSourceValue W hG X j = some ℓ ∧ ℓ ≤ t}.Finite := by
  by_cases hs : WP.Stable g n
  · let N := Fintype.card (FullIndex (sourceLift W g n hs X).group (hG g n hs X))
    refine (Set.finite_Iic N).subset ?_
    rintro j ⟨ℓ, h, _⟩
    rw [rankedSourceValue, dite_eq_left hs] at h
    obtain ⟨i, rfl, _⟩ := (rankedValue_eq_iff _ _ _ _).mp h
    exact Nat.succ_le_of_lt i.isLt
  · simp [rankedSourceValue, hs]

end WP.V5.Task2.CriticalMoving.Wrappers
