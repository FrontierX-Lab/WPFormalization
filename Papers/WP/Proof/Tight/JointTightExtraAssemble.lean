import Papers.WP.Proof.Tight.JointTightAssemble

/-! Preserve the original prefix when its representatives are enlarged by at most one class. -/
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

theorem unique_extra {s : ℕ} (f : Fin r → Fin s) (hf : Injective f) (hle : s ≤ r + 1)
    (j : Fin s) (hj : j ∉ range f) (t : Fin s) : t = j ∨ ∃ i, t = f i := by
  let g : Fin (r + 1) → Fin s := Fin.snoc f j
  have hg : Injective g := Fin.snoc_injective_of_injective hf hj
  have he : Fintype.card (Fin (r + 1)) = Fintype.card (Fin s) :=
    le_antisymm (Fintype.card_le_of_injective g hg) (by simpa only [Fintype.card_fin])
  obtain ⟨x,rfl⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,he⟩).2 t
  induction x using Fin.lastCases with
  | last => exact Or.inl (Fin.snoc_last _ _)
  | cast i => exact Or.inr ⟨i,Fin.snoc_castSucc _ _ _⟩

theorem cap_injective (Γ : Fin r → C₀) (h : geodesics.GoodTuple Γ) :
    Injective (fun i => C (Γ i)) := by
  intro i j e
  apply h.1
  rcases le_total (L₀ (Γ i)) (L₀ (Γ j)) with hl|hl
  · exact (h.2.1 j).2.1.2 _ e hl
  exact ((h.2.1 i).2.1.2 _ (Eq.symm e) hl).symm

set_option maxHeartbeats 1000000 in
-- The dependent surfaces in the two tuples agree through a change of their finite index.
theorem extra {s : ℕ} (hg : 2 ≤ g) (ht : geodesics.NoSimpleLengthTies (X := X))
    (Γ : Fin r → C₀) (hΓ : geodesics.GoodTuple Γ)
    (L : ℝ) (hL : ∀ i, L₀ (Γ i) ≤ L)
    (A : Fin s → C₀) (hA : ∀ i, geodesics.simple (A i) ∧ geodesics.IsProper (A i))
    (hLA : ∀ i, L₀ (A i) ≤ L) (hKeep : ∀ i, ∃ j, C (A j) = C (Γ i))
    (hTotal : s ≤ r + 1) (hInject : Injective (fun i => C (A i)))
    (hN : ∀ i j, C (A i) ≠ C (A j) → D (A i) (A j))
    (β : Fin k → C₀) (hs : ∀ i, geodesics.simple (β i))
    (hp : ∀ i, geodesics.IsProper (β i)) (hb : ∀ i, L₀ (β i) ≤ L)
    (hpair : ∀ i j, C (β i) ≠ C (β j) → D (β i) (β j))
    (hcross : ∀ i j, C (β i) ≠ C (A j) → D (β i) (A j)) :
    ∃ m ≤ k + 1, ∃ Δ : Fin (r + m) → C₀, geodesics.GoodTuple Δ ∧
      (∀ i : Fin r, Δ (i.castAdd m) = Γ i) ∧ (∀ i, L₀ (Δ i) ≤ L) ∧
      (∀ i, ∃ j, C (Δ j) = C (β i)) ∧ ∀ i, ∃ j, C (Δ j) = C (A i) := by
  choose f hf using hKeep
  have hfi : Injective f := by
    intro i j h
    apply cap_injective X Γ hΓ
    exact (hf i).symm.trans ((congrArg (fun t => C (A t)) h).trans (hf j))
  have cross (i j) (h : C (β i) ≠ C (Γ j)) :
      ∃ c : C₀, geodesics.simple c ∧ C c = C (Γ j) ∧ D (β i) c :=
    ⟨A (f j),(hA _).1,hf j,hcross _ _ (by rw [hf]; exact h)⟩
  by_cases h : ∃ t, t ∉ range f
  · obtain ⟨t,ht'⟩ := h
    let U : Fin (k + 1) → C₀ := Fin.snoc β (A t)
    have h0 (i : Fin k) : U i.castSucc = β i := Fin.snoc_castSucc _ _ _
    have h1 : U (Fin.last k) = A t := Fin.snoc_last _ _
    have hu (i) : geodesics.simple (U i) ∧ geodesics.IsProper (U i) ∧ L₀ (U i) ≤ L := by
      induction i using Fin.lastCases with
      | last => rw [h1]; exact ⟨(hA t).1,(hA t).2,hLA t⟩
      | cast i => rw [h0]; exact ⟨hs i,hp i,hb i⟩
    have hn (i j) (h : C (U i) ≠ C (U j)) : D (U i) (U j) := by
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · exact (h rfl).elim
      · rw [h1,h0] at h ⊢
        exact TightExtension.symmetric X _ _ (hcross _ _ (Ne.symm h))
      · rw [h0,h1] at h ⊢
        exact hcross _ _ h
      rw [h0,h0] at h ⊢
      exact hpair _ _ h
    have hd (i j) (h : C (U i) ≠ C (Γ j)) :
        ∃ c : C₀, geodesics.simple c ∧ C c = C (Γ j) ∧ D (U i) c := by
      induction i using Fin.lastCases with
      | last =>
        rw [h1]
        exact ⟨A (f j),(hA _).1,hf j,hN t _ (fun e => ht' ⟨j,(hInject e).symm⟩)⟩
      | cast i =>
        rw [h0] at h ⊢
        exact cross _ _ h
    obtain ⟨m,hm,Δ,hΔ,he,hl,hr⟩ := assemble_with X Γ hΓ hg ht L hL U
      (fun i => (hu i).1) (fun i => (hu i).2.1) (fun i => (hu i).2.2) hn hd
    refine ⟨m,hm,Δ,hΔ,he,hl,?_,?_⟩
    · intro i
      exact (hr i.castSucc).imp fun _ e => e.trans (congrArg (geodesics.cap) (h0 i))
    intro j
    obtain rfl|⟨i,rfl⟩ := unique_extra f hfi hTotal t ht' j
    · exact (hr (Fin.last k)).imp fun _ e => e.trans (congrArg (geodesics.cap) h1)
    exact ⟨i.castAdd m,(congrArg (geodesics.cap) (he i)).trans (hf i).symm⟩
  push Not at h
  obtain ⟨m,hm,Δ,hΔ,he,hl,hr⟩ := assemble_with X Γ hΓ hg ht L hL β hs hp hb hpair cross
  refine ⟨m,by omega,Δ,hΔ,he,hl,hr,?_⟩
  intro j
  obtain ⟨i,rfl⟩ := h j
  exact ⟨i.castAdd m,(congrArg (geodesics.cap) (he i)).trans (hf i).symm⟩

end WP.V5.GenuineChildCut.TightAssemble
end
