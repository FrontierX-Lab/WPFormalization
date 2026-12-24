import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingLoopCut

/-! A simple frontier loop can be read in either orientation. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair

open WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier WP.V5.Local.Statements
namespace Trinion.Walk

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.FreeLoops
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.Axial.Classification WP.V5.Local.WordMinimum
open scoped unitInterval


private theorem loop_ext {X : Type*} [TopologicalSpace X] {f g : ClosedLoop X}
    (e : (f.map : unitInterval → X) = g.map) : f = g := by
  have h : f.map = g.map := ContinuousMap.ext (congrFun e)
  cases f
  cases g
  congr

theorem reverse {X : Type*} [TopologicalSpace X] (f : ClosedLoop X)
    (hf : f.Simple) : f.reverse.Simple := by
  let s (t : unitInterval) := if t = 0 then 0 else unitInterval.symm t
  have hm (t : unitInterval) (ht : t ∈ Ico (0 : unitInterval) 1) :
      s t ∈ Ico (0 : unitInterval) 1 ∧ s (s t) = t ∧ f.reverse.map t = f.map (s t) := by
    by_cases h : t = 0
    · subst t
      have he : s 0 = 0 := by simp [s]
      rw [he,he]
      refine ⟨ht,rfl,?_⟩
      change f.map (unitInterval.symm 0) = _
      rw [unitInterval.symm_zero,f.closed]
    have h0 : unitInterval.symm t ≠ 0 := by
      intro e
      apply ht.2.ne
      simpa using congrArg unitInterval.symm e
    have ht₀ : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1
      (fun he => h (Subtype.ext he.symm))
    have he : s t = unitInterval.symm t := ite_eq_right h
    rw [he]
    exact ⟨⟨sub_nonneg.mpr t.property.2,sub_lt_self _ ht₀⟩,
      (ite_eq_right h0).trans (unitInterval.symm_symm t),rfl⟩
  intro x hx y hy e
  obtain ⟨hx',hx₀,hx₁⟩ := hm x hx
  obtain ⟨hy',hy₀,hy₁⟩ := hm y hy
  exact hx₀.symm.trans ((congrArg s (hf hx' hy' (hx₁.symm.trans (e.trans hy₁)))).trans hy₀)

variable {Δ : Subgroup SL(2, ℝ)} [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {γ : Δ}

theorem homotopic (f : ClosedLoop (WP.Geometry.HyperbolicModel.OrbitSurface Δ))
    (hf : f.Simple) (A : C(unitInterval, ℍ)) (hA : A 1 = (γ : SL(2, ℝ)) • A 0)
    (h : f.UnorientedFreelyHomotopic (SubgroupLoops.projectedLoop Δ A γ hA)) :
    ∃ u : Loop Δ γ, u.trace ⊆ f.trace := by
  rcases h with H | H
  all_goals obtain ⟨J⟩ := H
  · obtain ⟨B,hB,hend⟩ := exists_lift_of_freelyHomotopic Δ _ f ⟨J.symm⟩ A rfl γ hA
    have he : SubgroupLoops.projectedLoop Δ B γ hend = f := loop_ext hB
    refine ⟨⟨B,hend,he.symm ▸ hf⟩,?_⟩
    change (SubgroupLoops.projectedLoop Δ B γ hend).trace ⊆ _
    rw [he]
  · let A' := A.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
    have ha : A' 1 = ((γ⁻¹ : Δ) : SL(2, ℝ)) • A' 0 := by
      change A (unitInterval.symm 1) = (γ : SL(2, ℝ))⁻¹ • A (unitInterval.symm 0)
      rw [unitInterval.symm_one,unitInterval.symm_zero,hA,inv_smul_smul]
    obtain ⟨B,hB,hend⟩ := exists_lift_of_freelyHomotopic Δ _ f ⟨J.symm⟩ A' rfl γ⁻¹ ha
    let C := B.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
    have hc : C 1 = (γ : SL(2, ℝ)) • C 0 := by
      change B (unitInterval.symm 1) = (γ : SL(2, ℝ)) • B (unitInterval.symm 0)
      rw [unitInterval.symm_one,unitInterval.symm_zero,hend,Subgroup.coe_inv,smul_inv_smul]
    have he : SubgroupLoops.projectedLoop Δ C γ hc = f.reverse :=
      loop_ext (funext fun t => congrFun hB (unitInterval.symm t))
    refine ⟨⟨C,hc,he.symm ▸ reverse f hf⟩,?_⟩
    change (SubgroupLoops.projectedLoop Δ C γ hc).trace ⊆ _
    rw [he]
    rintro _ ⟨t,rfl⟩
    exact ⟨unitInterval.symm t,rfl⟩

end Trinion.Walk
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
