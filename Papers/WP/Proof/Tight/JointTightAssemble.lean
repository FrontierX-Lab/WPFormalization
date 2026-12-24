import Papers.WP.Proof.Tight.JointTightStraight
import Papers.WP.Proof.Tight.JointTightExtension

/-! Append new capped classes while keeping the original tight prefix exactly. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightAssemble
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
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
open WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum WP.V5.Local.CoreCover
open WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift ConvexDomain
open TightFill
open WP.V5.Local.BorderedWP
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification

open TightGeometry TightExtension TightStraight

variable {g n r k : ℕ} (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0))
local notation "C₀" => geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X
local notation "C" => geodesics.cap
local notation "L₀" => geodesics.length
local notation "D" => geodesics.disjoint

variable (Γ : Fin r → geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X)
    (hΓ : geodesics.GoodTuple Γ)
    (hg : 2 ≤ g) (ht : geodesics.NoSimpleLengthTies (X := X))
    (L : ℝ) (hL : ∀ i, L₀ (Γ i) ≤ L)
    (β : Fin k → geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X)
    (hs : ∀ i, geodesics.simple (β i))
    (hp : ∀ i, geodesics.IsProper (β i)) (hb : ∀ i, L₀ (β i) ≤ L)
    (hpair : ∀ i j, C (β i) ≠ C (β j) → D (β i) (β j))

include hΓ hL hs hb hpair in
theorem grow (hβ : ∀ i, geodesics.IsTight (β i))
    (hcross : ∀ i j, C (β i) ≠ C (Γ j) → D (β i) (Γ j)) :
    ∃ m ≤ k, ∃ Δ : Fin (r + m) → C₀, geodesics.GoodTuple Δ ∧
      (∀ i : Fin r, Δ (i.castAdd m) = Γ i) ∧ (∀ i, L₀ (Δ i) ≤ L) ∧
      (∀ i, ∃ j, C (Δ j) = C (β i)) ∧
      ∀ j, (∃ i, Δ j = Γ i) ∨ ∃ i, Δ j = β i := by
  induction k with
  | zero =>
    exact ⟨0,le_rfl,Γ,hΓ,fun _ => rfl,hL,fun i => Fin.elim0 i,fun j => Or.inl ⟨j,rfl⟩⟩
  | succ k ih =>
    let t := Fin.last k
    obtain ⟨m,hm,Δ,hΔ,he,hl,hi,hj⟩ := ih (fun i => β i.castSucc)
      (fun i => hs i.castSucc) (fun i => hb i.castSucc)
      (fun i j => hpair i.castSucc j.castSucc)
      (fun i => hβ i.castSucc) (fun i j => hcross i.castSucc j)
    have src (j) : (∃ i, Δ j = Γ i) ∨ ∃ i, Δ j = β i := by
      obtain h|⟨i,h⟩ := hj j
      · exact Or.inl h
      exact Or.inr ⟨i.castSucc,h⟩
    by_cases h : ∃ j, C (Δ j) = C (β t)
    · refine ⟨m,by omega,Δ,hΔ,he,hl,?_,src⟩
      intro i
      induction i using Fin.lastCases
      · exact h
      rename_i i
      exact hi i
    have hn (j) : C (β t) ≠ C (Δ j) := by
      intro e
      exact h ⟨j,e.symm⟩
    have ho : β t ∉ range Δ := by
      rintro ⟨j,hj⟩
      exact hn j (congrArg (geodesics.cap) hj.symm)
    have hd (j) : D (β t) (Δ j) := by
      obtain ⟨i,e⟩|⟨i,e⟩ := src j
      · rw [e]
        exact hcross t i (e ▸ hn j)
      rw [e]
      exact hpair t i (e ▸ hn j)
    let Δ' : Fin (r + m + 1) → C₀ := Fin.snoc Δ (β t)
    have h0 (i : Fin (r + m)) : Δ' i.castSucc = Δ i := Fin.snoc_castSucc _ _ _
    have h1 : Δ' (Fin.last (r + m)) = β t := Fin.snoc_last _ _
    refine ⟨m + 1,by omega,Δ',TightExtension.append X Δ hΔ (β t)
      (geodesics.simple_primitive _ (hs t)) (hβ t) (hs t) ho hd,?_,?_,?_,?_⟩
    · exact fun i => (h0 (i.castAdd m)).trans (he i)
    · intro i
      induction i using Fin.lastCases
      · exact (congrArg (geodesics.length) h1).trans_le (hb t)
      rename_i i
      exact (congrArg (geodesics.length) (h0 i)).trans_le (hl i)
    · intro i
      induction i using Fin.lastCases with
      | last => exact ⟨_,congrArg (geodesics.cap) h1⟩
      | cast i =>
        obtain ⟨j,hj'⟩ := hi i
        exact ⟨j.castSucc,(congrArg (geodesics.cap) (h0 j)).trans hj'⟩
    intro j
    induction j using Fin.lastCases
    · exact Or.inr ⟨t,h1⟩
    rename_i j
    obtain ⟨i,e⟩|⟨i,e⟩ := src j
    · exact Or.inl ⟨i,(h0 j).trans e⟩
    exact Or.inr ⟨i,(h0 j).trans e⟩

include hΓ hg ht hL hs hp hb hpair in
theorem assemble_with (hcross : ∀ i j, C (β i) ≠ C (Γ j) →
    ∃ c : C₀, geodesics.simple c ∧ C c = C (Γ j) ∧ D (β i) c) :
    ∃ m ≤ k, ∃ Δ : Fin (r + m) → C₀, geodesics.GoodTuple Δ ∧
      (∀ i : Fin r, Δ (i.castAdd m) = Γ i) ∧ (∀ i, L₀ (Δ i) ≤ L) ∧
      ∀ i, ∃ j, C (Δ j) = C (β i) := by
  choose a ha sa ea la using fun i => exists_tight X hg ht (β i) (hs i) (hp i)
  have pair (i j) (h : C (a i) ≠ C (a j)) : D (a i) (a j) := by
    rw [ea,ea] at h
    exact TightStraight.disjoint X hg (β i) (β j) (a i) (a j) (hs i) (hs j)
      (sa i) (sa j) (ha i) (ha j) (ea i) (ea j) h (hpair _ _ h)
  have cross (i j) (h : C (a i) ≠ C (Γ j)) : D (a i) (Γ j) := by
    rw [ea] at h
    obtain ⟨c,hc,ec,hd⟩ := hcross i j h
    exact TightStraight.disjoint X hg (β i) c (a i) (Γ j) (hs i) hc (sa i)
      (hΓ.2.1 j).2.2.1 (ha i) (hΓ.2.1 j).2.1 (ea i) ec.symm (by rw [ec]; exact h) hd
  obtain ⟨m,hm,Δ,hΔ,he,hl,h,_⟩ :=
    grow X Γ hΓ L hL a sa (fun i => (la i).trans (hb i)) pair ha cross
  exact ⟨m,hm,Δ,hΔ,he,hl,fun i => (h i).imp fun _ e => e.trans (ea i)⟩

include hΓ hg ht hL hs hp hb hpair in
theorem assemble (hcross : ∀ i j, C (β i) ≠ C (Γ j) → D (β i) (Γ j)) :
    ∃ m ≤ k, ∃ Δ : Fin (r + m) → C₀, geodesics.GoodTuple Δ ∧
      (∀ i : Fin r, Δ (i.castAdd m) = Γ i) ∧ (∀ i, L₀ (Δ i) ≤ L) ∧
      ∀ i, ∃ j, C (Δ j) = C (β i) :=
  assemble_with X Γ hΓ hg ht L hL β hs hp hb hpair
    (fun i j h => ⟨Γ j,(hΓ.2.1 j).2.2.1,rfl,hcross i j h⟩)

end WP.V5.GenuineChildCut.TightAssemble
end
