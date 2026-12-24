import Papers.WP.Proof.Tight.JointCuspCylinder
import Papers.WP.Proof.Local.BorderedSource.ReferenceCuspCutVertex
import Papers.WP.Proof.Local.BorderedSource.ReferencePlanePunctures

/-! The logarithm has a closed branch on every finite peripheral away from zero. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspGerm
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open CuspChallenge WP.V5.Local.BasedCarrier
open scoped unitInterval
open CuspOrient CuspStraight CuspAtlas CuspPassage CuspSecant
open WP.V5.Local.Statements CuspPartition CuspInner
open CuspLens
open Metric
open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicModel.SubgroupLoops (projectedLoop)
open WP.V5.Local.ConformalWitness.CuspDiskFamily

lemma branch (p : ℂ) (hp : p ≠ 0) (f : C(I, ℂ)) (he : f 0 = f 1)
    (h : ∀ t, f t ∈ ball p ‖p‖) :
    ∃ g : C(I, ℂ), (∀ t, Complex.exp (g t) = f t) ∧ g 0 = g 1 := by
  let B := ball p ‖p‖
  let _ : ContractibleSpace B := (convex_ball p ‖p‖).contractibleSpace ⟨_, h 0⟩
  let _ : LocallyPathConnectedSpace B := (convex_ball p ‖p‖).locallyPathConnectedSpace
  let α : C(B, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hn (z : B) : α z ∈ ({0} : Set ℂ)ᶜ := by
    intro hz
    change z.val = 0 at hz
    have hh := mem_ball.mp z.property
    rw [hz, dist_zero_left] at hh
    exact lt_irrefl _ hh
  let a : B := ⟨p, mem_ball_self (norm_pos_iff.mpr hp)⟩
  obtain ⟨G, ⟨_, hG⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    α (a₀ := a) (Complex.exp_log hp) hn
  let β : C(I, B) := ⟨fun t => ⟨f t, h t⟩, f.continuous.subtype_mk _⟩
  exact ⟨G.comp β, fun t => congrFun hG (β t), congrArg G (show β 0 = β 1 from Subtype.ext he)⟩

variable {R : CofiniteSurfaceGroup} {n : ℕ} (Q : PeripheralSystem R.val (n + 1))
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Δ" => l.group
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
local notation "p₀" => newPoint Δ (peripheralCuspClassEquiv R.val l Q (Fin.last n))
local notation "T" => {p : FilledPoint Δ // p ≠ p₀}

lemma loop (j : Fin (n + 1)) (U : Set (FilledPoint (Δ))) (hU : IsOpen U)
    (hC : newPoint (Δ) (peripheralCuspClass R.val l Q j) ∈ U) :
    ∃ G : C(I, ℍ), G 1 = (Q.generator j : PSL2) • G 0 ∧ (π₀) (G 0) = (π₀) (G 1) ∧
      ∀ t, oldPoint (Δ) ((π₀) (G t)) ∈ U := by
  let a := peripheralPrimitive R.val l Q j
  let w := UpperHalfPlane.I
  let p : Path w ((a.val : SL(2, ℝ)) • w) := PathConnectedSpace.somePath _ _
  let F : C(I, ℍ) := p.toContinuousMap
  have hEnd : F 1 = (a.val : SL(2, ℝ)) • F 0 := by
    change p 1 = (a.val : SL(2, ℝ)) • p 0
    rw [p.target, p.source]
  let f := projectedLoop (Δ) F a.val hEnd
  obtain ⟨g, hfg, hg⟩ := freelyHomotopic_in_original_cusp_neighborhood (Δ)
    f F rfl a.val hEnd a 1 1 (by simp) U hU hC
  obtain ⟨G, hG, hGEnd⟩ := exists_lift_of_freelyHomotopic (Δ) f g hfg F rfl a.val hEnd
  have hπ (t : I) : (π₀) (G t) = g.map t := congrFun hG t
  refine ⟨G, ?_, (hπ 0).trans (g.closed.trans (hπ 1).symm), fun t => ?_⟩
  · have hAct := lift_action R.val l a.val (G 0)
    change (l.equivalence (peripheralLift R.val l Q j) : PSL2) • G 0 =
      (a.val : SL(2, ℝ)) • G 0 at hAct
    rw [peripheralLift_project] at hAct
    exact hGEnd.trans hAct.symm
  rw [hπ]
  exact hg t

def plane (D : (T) ≃ₜ ℂ) : C(ℍ, ℂ) :=
  ⟨fun z => D (oldInPlane Q l ((π₀) z)), D.continuous.comp
    ((continuous_oldInPlane Q l).comp (OrbitSurface.continuous_projection (Δ)))⟩

lemma nonzero (D : (T) ≃ₜ ℂ) (i : Fin n) (hi : D (labelInPlane Q l i) = 0) :
    ∀ z, plane Q l D z ≠ 0 := by
  intro z hz
  have h := congrArg Subtype.val (D.injective
    (show D (oldInPlane Q l ((π₀) z)) = D (labelInPlane Q l i) from hz.trans hi.symm))
  change Sum.inl _ = Sum.inr _ at h
  cases h

theorem closed_log (D : (T) ≃ₜ ℂ) (i j : Fin n) (hi : D (labelInPlane Q l i) = 0)
    (hj : j ≠ i) :
    ∃ (G : C(I, ℍ)) (g : C(I, ℂ)), G 1 = (Q.generator j.castSucc : PSL2) • G 0 ∧
      (∀ t, Complex.exp (g t) = plane Q l D (G t)) ∧ g 0 = g 1 := by
  let p := D (labelInPlane Q l j)
  have hp : p ≠ 0 := by
    intro h
    have he := D.injective (h.trans hi.symm)
    exact hj (Fin.castSucc_injective n ((peripheralCuspClassEquiv R.val l Q).injective
      (Sum.inr.inj (congrArg Subtype.val he))))
  have hOpen := D.continuous.isOpen_preimage (ball p ‖p‖) isOpen_ball
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp hOpen
  have hC : labelInPlane Q l j ∈ Subtype.val ⁻¹' U := by
    rw [he]
    exact mem_ball_self (norm_pos_iff.mpr hp)
  obtain ⟨G, hG, hπ, h⟩ := loop Q l j.castSucc U hU hC
  let f := (plane Q l D).comp G
  have hf : f 0 = f 1 := congrArg (fun x => D (oldInPlane Q l x)) hπ
  have hB (t : I) : f t ∈ ball p ‖p‖ := by
    have h₁ : oldInPlane Q l ((π₀) (G t)) ∈ Subtype.val ⁻¹' U := h t
    rw [he] at h₁
    exact h₁
  obtain ⟨g, hg, hg'⟩ := branch p hp f hf hB
  exact ⟨G, g, hG, hg, hg'⟩

end WP.V5.GenuineChildCut.CuspGerm
end
