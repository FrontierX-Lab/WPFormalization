import Papers.WP.Proof.Tight.JointTightReturn
import Papers.WP.Proof.Tight.JointTightRadius

/-! In the absence of earlier intersections, add the simple return axis.
If its filled class already occurs, replace just that representative.
The original list of filled classes injects into the resulting list. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightExtra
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
open TightMarkedCaps TightShortArc

variable {Λ Δ : SurfaceGroup} {r : ℕ} {T : Type}
    (N : Cover Λ Δ) (tag : Deck Λ → T)
    (hr : ∀ u v, tag u = tag v ↔ pslConjugateOrInverse (N.deck u) (N.deck v))
    (A : Fin r → PSLAxis Λ) (hA : IsSimpleCut Λ A)
    (a : PSLAxis Λ) (b : PSLAxis Λ)

lemma avoid_subset {k : ℕ} (i : Fin k → Fin r) (hn : ¬(TightTurn.hits A a).Nonempty) :
    ¬(TightTurn.hits (A ∘ i) a).Nonempty := by
  rintro ⟨t,ht⟩
  have he : projection Λ (a.axis t) ∈ downstairsCut Λ (A ∘ i) := not_not.mp ht
  obtain ⟨j,hj⟩ := mem_iUnion.mp he
  exact hn ⟨t,fun h => h (mem_iUnion.mpr ⟨i j,hj⟩)⟩

lemma add_axis (h : IsSimpleCut Λ A) (hb : Embedded b)
    (hd : ∀ i, Disjoint (pslAxisTrace Λ b) (pslAxisTrace Λ (A i))) :
    IsSimpleCut Λ (Fin.snoc A b : Fin (r+1) → PSLAxis Λ) := by
  let B : Fin (r+1) → PSLAxis Λ := Fin.snoc A b
  have he (i) : B (Fin.castSucc i) = A i := Fin.snoc_castSucc _ _ _
  have hf : B (Fin.last r) = b := Fin.snoc_last _ _
  change IsSimpleCut Λ B
  constructor
  · intro i
    induction i using Fin.lastCases
    · rw [hf]; exact hb
    rw [he]; exact h.1 _
  intro i j hij
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · exact (hij rfl).elim
  · rw [hf,he]; exact hd _
  · rw [he,hf]; exact (hd _).symm
  rw [he,he]
  exact h.2 _ _ (fun h => hij (congrArg Fin.castSucc h))

include hr hA in
theorem enlarge (hn : ¬(TightTurn.hits A a).Nonempty)
    (hb : Embedded b) {s t : ℝ} (hret : (b.deck : PSL2) • a.axis s = a.axis t)
    {L : ℝ} (h₁ : ∀ i, (A i).period ≤ L) (h₂ : b.period ≤ L)
    (hi : Injective (fun i => tag (A i).deck)) :
    ∃ k ≤ r + 1, ∃ B : Fin k → PSLAxis Λ, IsSimpleCut Λ B ∧ b ∈ range B ∧
      (∀ i, (B i).period ≤ L) ∧ Injective (fun i => tag (B i).deck) ∧
      (∀ i, B i = b ∨ B i ∈ range A) ∧ ∀ i, ∃ j, tag (B j).deck = tag (A i).deck := by
  classical
  let I := {i : Fin r // tag (A i).deck ≠ tag b.deck}
  let k := Fintype.card I
  let e := (Fintype.equivFin I).symm
  let j : Fin k → Fin r := fun i => (e i).val
  let C := A ∘ j
  have hj : Injective j := Subtype.val_injective.comp e.injective
  have hc (i) : tag (C i).deck ≠ tag b.deck := (e i).property
  have hs : IsSimpleCut Λ C :=
    ⟨fun i => hA.1 (j i),fun i l h => hA.2 _ _ (mt (@hj i l) h)⟩
  have hx (i) : ¬pslConjugateOrInverse (C i).deck b.deck := by
    rintro ⟨d,hd|hd⟩
    · exact hc i ((hr _ _).mpr ⟨N.deck d,Or.inl (by rw [hd,map_mul,map_mul,map_inv])⟩)
    exact hc i ((hr _ _).mpr ⟨N.deck d,Or.inr (by rw [hd,map_mul,map_mul,map_inv,map_inv])⟩)
  obtain ⟨v,hv⟩ := TightReturn.chamber a C (avoid_subset A a j hn) b hret
  have hd := TightMarkedArc.disjoint C b (TightReturn.no_hits b C hs hx v hv)
  let B : Fin (k+1) → PSLAxis Λ := Fin.snoc C b
  have he (i) : B (Fin.castSucc i) = C i := Fin.snoc_castSucc _ _ _
  have hf : B (Fin.last k) = b := Fin.snoc_last _ _
  have hsub (i) : B i = b ∨ B i ∈ range A := by
    induction i using Fin.lastCases
    · exact Or.inl hf
    exact Or.inr ⟨_,(he _).symm⟩
  have hk : k ≤ r := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective j hj
  refine ⟨k+1,by omega,B,add_axis C b hs hb hd,⟨_,hf⟩,?_,?_,hsub,?_⟩
  · intro i
    rcases hsub i with h|⟨l,h⟩
    · rw [h];exact h₂
    rw [← h];exact h₁ l
  · intro i l heq
    change tag (B i).deck = tag (B l).deck at heq
    induction i using Fin.lastCases <;> induction l using Fin.lastCases
    · rfl
    · rw [hf,he] at heq
      exact (hc _ heq.symm).elim
    · rw [he,hf] at heq
      exact (hc _ heq).elim
    rw [he,he] at heq
    exact congrArg Fin.castSucc (hj (hi heq))
  intro i
  by_cases h : tag (A i).deck = tag b.deck
  · exact ⟨Fin.last k,by rw [hf,h]⟩
  obtain ⟨l,hl⟩ := e.surjective ⟨i,h⟩
  have hjl : j l = i := congrArg Subtype.val hl
  exact ⟨l.castSucc,by rw [he,show C l = A i from congrArg A hjl]⟩

def Result (L D : ℝ) : Prop :=
  ∃ k ≤ r+1, ∃ B : Fin k → PSLAxis Λ, IsSimpleCut Λ B ∧ (∀ i, (B i).period ≤ L) ∧
    (∀ i, tag (B i).deck ≠ tag 1) ∧ Injective (fun i => tag (B i).deck) ∧
    (∀ i, ∃ j, tag (B j).deck = tag (A i).deck) ∧ Arc B N.deck.ker D

include hr in
lemma survives (hmin : ∀ u, tag u = tag a.deck → a.period ≤ physicalLength (u : PSL2))
    {s t : ℝ} (hst : s < t) (hshort : t - s < a.period)
    (d : Deck Λ) (hd : (d : PSL2) • a.axis s = a.axis t) : N.deck d ≠ 1 := by
  intro he
  have hm : tag (a.deck * d⁻¹) = tag a.deck := by
    apply (hr _ _).mpr
    rw [map_mul,map_inv,he,inv_one,mul_one]
    exact pslConjugateOrInverse_equivalence.refl _
  have h := (hmin _ hm).trans (length_le_move _ (a.axis t))
  have ht : ((a.deck * d⁻¹ : Deck Λ) : PSL2) • a.axis t = a.axis (s + a.period) := by
    rw [← hd,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul,a.translates]
  rw [ht,a.isometry.dist_eq,Real.dist_eq,abs_of_neg (by linarith : t - (s + a.period) < 0)] at h
  linarith

include hr hA in
theorem extra (hfin : ShortSpectrum Λ) (hax : Axes N)
    (hpos : ∀ d : Deck Δ, d ≠ 1 → IsAxial (d : PSL2))
    (hstrict : TightHit.Strict N a)
    (hmin : ∀ u, tag u = tag a.deck → a.period ≤ physicalLength (u : PSL2))
    (hn : ¬Embedded a) (h₀ : ∀ i, tag (A i).deck ≠ tag 1)
    (hi : Injective (fun i => tag (A i).deck)) (he : ∀ i, tag (A i).deck ≠ tag a.deck)
    {L δ : ℝ} (hδ : 0 < δ) (h₁ : ∀ i, (A i).period ≤ L) (ha : a.period ≤ L)
    (hlow : ∀ b : PSLAxis Λ, tag b.deck ≠ tag 1 → δ ≤ b.period) :
    Result N tag A L (L + 4 / δ) := by
  have hu := TightHit.primitive N hfin hax hpos a hstrict
  by_cases hh : (TightTurn.hits A a).Nonempty
  · refine ⟨r,by omega,A,hA,h₁,h₀,hi,fun i => ⟨i,rfl⟩,?_⟩
    obtain ⟨E,F,hEF,f,r,hf,hp,hle,h⟩ := TightHit.hit N hfin hax hpos A hA a hstrict
      (fun i h => he i ((hr _ _).mpr h)) hh
    exact ⟨E,F,hEF,f,r,hf,hp,hle.trans (ha.trans (le_add_of_nonneg_right (by positivity))),h⟩
  obtain ⟨s,t,hst,hs,hq,hg⟩ := TightReturn.shortest a hn
  obtain ⟨d,hd⟩ := (projection_eq_iff Λ _ _).mp hq
  have hp := survives N tag hr a hmin hst hs d hd
  obtain ⟨b,rfl,hb⟩ := TightReturn.close a hst hg d hd (hax _ (hpos _ hp))
  have hz : tag b.deck ≠ tag 1 := by
    intro h
    have hc := (hr 1 b.deck).mp h.symm
    rw [map_one] at hc
    obtain ⟨c,h|h⟩ := hc
    · exact hp (by simpa using h)
    exact hp (by simpa using h)
  have hlen : b.period < a.period := by
    have h := length_le_move (b.deck : PSL2) (a.axis s)
    change (b.deck : PSL2) • a.axis s = a.axis t at hd
    rw [hd,a.isometry.dist_eq,Real.dist_eq,abs_sub_comm,abs_of_pos (sub_pos.mpr hst)] at h
    exact lt_of_le_of_lt ((pslWaistLength_eq_period _ b.axis b.isometry _
      b.period_pos b.translates).symm.trans_le h) hs
  have hy : tag b.deck ≠ tag a.deck := fun h => hlen.not_ge
    ((hmin _ h).trans_eq (pslWaistLength_eq_period _ b.axis b.isometry _
      b.period_pos b.translates))
  obtain ⟨k,hk,B,hB,⟨i,hbi⟩,h₂,hing,hsub,hpre⟩ :=
    enlarge N tag hr A hA a b hh hb hd h₁ (hlen.le.trans ha) hi
  have ineq {z : T} (h₁ : tag b.deck ≠ z) (h₂ : ∀ i, tag (A i).deck ≠ z) (j) :
      tag (B j).deck ≠ z := by
    rcases hsub j with h|⟨l,h⟩
    · rw [h];exact h₁
    rw [← h];exact h₂ _
  refine ⟨k,hk,B,hB,h₂,ineq hz h₀,hing,hpre,?_⟩
  obtain ⟨x,⟨u,rfl⟩,hx⟩ := TightRadius.join b a hst hs hd δ hδ (hlow _ hz)
  let W : LiftedWall Λ B := ⟨range b.axis, i, 1, by simp [hbi]⟩
  have hw : (b.deck : PSL2) • b.axis u ∈ W.val :=
    ⟨u + b.period,(b.translates u).symm⟩
  have hsep := TightHit.separated N B W _ hu
    (fun j h => ineq hy he j ((hr _ _).mpr h))
  obtain ⟨E,F,hEF,f,r,hf,hp,hle,h⟩ := of_pair B hB _ _ _ hsep _ _ hw
    ⟨b.axis u, mem_range_self u,rfl⟩
  exact ⟨E,F,hEF,f,r,hf,hp,hle.trans (hx.trans (add_le_add_left ha _)),h⟩

end WP.V5.GenuineChildCut.TightExtra
end
