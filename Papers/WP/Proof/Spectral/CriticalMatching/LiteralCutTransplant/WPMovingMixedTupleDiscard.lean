import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingMixedModel
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.OriginalGoodPants

/-! The marked loss in Appendix K.2 counts exactly the disjoint physical
Campbell tuples with at least one rejected marked pants. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set WP.External WP.V5.Critical.DisjointPants
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open scoped BigOperators Classical

/-- All-good original Campbell tuples are precisely the independent choices
of ordered injections from the retained catalogue in each disjoint window.
Thus a mixed factorial deficit has the literal complement cardinality
needed for the marked Campbell calculation. -/
theorem moving_edge_mixed_loss_eq_rejected_tuple_card
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,uT} G H)
    {g n d : ℕ} (X : G.Moduli g n (fun _=>0)) (L : ℝ) (I : Fin d → Set ℝ)
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (C : Fin d → Finset (H.Primitive g n X))
    (hC : ∀ i, ∀ γ ∈ C i, γ ∈ H.shortPlanar X 2 L ∧ H.length γ ∈ I i)
    (hDis : ∀ i j, ∀ γ ∈ C i, ∀ κ ∈ C j, γ ≠ κ → T.disjoint γ κ)
    (α : Fin d → ℕ) :
    let e := movingBinSlot α
    let B := {p : OrderedTuple T X L // ∀ j, H.length (p.val.val j) ∈ I (e j).1}
    windowCount T X L (fun j => I (e j).1) - ∏ i, (C i).card.descFactorial (α i) =
      Nat.card {p : B // ¬∀ j, p.val.val.val j ∈ C (e j).1} := by
  classical
  let e := movingBinSlot α
  let B := {p : OrderedTuple T X L // ∀ j, H.length (p.val.val j) ∈ I (e j).1}
  let A := (i : Fin d) → Fin (α i) ↪ ↥(C i)
  let good (p : B) : Prop := ∀ j, p.val.val.val j ∈ C (e j).1
  let take (f : A) (j : Fin (Fintype.card (Σ i : Fin d,Fin (α i)))) :
      H.Primitive g n X := (f (e j).1 (e j).2).val
  have hTake (f : A) (j : Fin (Fintype.card (Σ i : Fin d,Fin (α i)))) :
      take f j ∈ C (e j).1 := (f (e j).1 (e j).2).property
  have takeInj (f : A) : Function.Injective (take f) := by
    intro j k hjk
    apply e.injective
    have hIdx : (e j).1 = (e k).1 := by
      by_contra h
      apply Set.disjoint_left.mp (hI h) (hC _ _ (hTake f j)).2
      exact hjk.symm ▸ (hC _ _ (hTake f k)).2
    have hSlots (a b : Σ i : Fin d,Fin (α i))
        (h : a.1 = b.1) (he : (f a.1 a.2).val = (f b.1 b.2).val) : a=b := by
      obtain ⟨i,J⟩ := a
      obtain ⟨k,K⟩ := b
      change i=k at h
      subst k
      exact congrArg (Sigma.mk i) ((f i).injective (Subtype.ext he))
    exact hSlots (e j) (e k) hIdx hjk
  let build (f : A) : {p : B // good p} :=
    ⟨⟨⟨⟨take f,takeInj f,fun j => (hC _ _ (hTake f j)).1⟩,
       fun j k hjk => hDis _ _ _ (hTake f j) _ (hTake f k) ((takeInj f).ne hjk)⟩,
       fun j => (hC _ _ (hTake f j)).2⟩,hTake f⟩
  let read (p : {p : B // good p}) (i : Fin d) : Fin (α i) ↪ ↥(C i) :=
    { toFun := fun k => ⟨p.val.val.val.val (e.symm ⟨i,k⟩), by
        simpa only [Equiv.apply_symm_apply] using p.property (e.symm ⟨i,k⟩)⟩
      inj' := by
        intro j k h
        have he := e.symm.injective (p.val.val.val.property.1 (congrArg Subtype.val h))
        exact eq_of_heq (Sigma.mk.inj he).2 }
  have hBuild : Function.Bijective build := by
    constructor
    · have hLeft : Function.LeftInverse read build := by
        intro f
        funext i
        apply Function.Embedding.ext
        intro k
        apply Subtype.ext
        change (f (e (e.symm ⟨i,k⟩)).1 (e (e.symm ⟨i,k⟩)).2).val = (f i k).val
        rw [Equiv.apply_symm_apply]
      exact hLeft.injective
    · intro p
      refine ⟨read p,?_⟩
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      funext j
      change p.val.val.val.val (e.symm ⟨(e j).1,(e j).2⟩) = _
      rw [show (⟨(e j).1,(e j).2⟩ : Σ i : Fin d,Fin (α i)) = e j from Sigma.eta _,
        Equiv.symm_apply_apply]
  have hGood : Nat.card {p : B // good p} = ∏ i, (C i).card.descFactorial (α i) := by
    rw [← Nat.card_congr (Equiv.ofBijective build hBuild),Nat.card_eq_fintype_card,Fintype.card_pi]
    simp only [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]
  have hSplit := Nat.card_congr (Equiv.sumCompl good)
  rw [Nat.card_sum,hGood] at hSplit
  change Nat.card B - ∏ i, (C i).card.descFactorial (α i) =
    Nat.card {p : B // ¬ good p}
  omega


/-- For the original (K.12) good pants, the factorial deficit counts the
rejected physical tuples. Disjointness is supplied by the actual metric
separation in the good-pants definition. -/
theorem moving_edge_original_good_mixed_loss_eq_rejected_tuple_card
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {T : MulticurveTopology.{u,v,w,uT} G H}
    {A : AmbientRealization H} (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {g n d : ℕ} (hg : 1 ≤ g) (X : G.Moduli g n (fun _ => 0))
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (S R : ℝ) (hR : 0 ≤ R) (I : Fin d → Set ℝ)
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) (α : Fin d → ℕ) :
    let e := movingBinSlot α
    let C (i : Fin d) := originalMovingGoodBin AC Cuts hg X S l R (I i)
    let B := {p : OrderedTuple T X S // ∀ j, H.length (p.val.val j) ∈ I (e j).1}
    windowCount T X S (fun j => I (e j).1) - ∏ i, (C i).card.descFactorial (α i) =
      Nat.card {p : B // ¬∀ j, p.val.val.val j ∈ C (e j).1} := by
  let C (i : Fin d) := originalMovingGoodBin AC Cuts hg X S l R (I i)
  have hC (i : Fin d) (γ : H.Primitive g n X) (hγ : γ ∈ C i) :
      γ ∈ H.shortPlanar X 2 S ∧ H.length γ ∈ I i := by
    obtain ⟨hWin,hMem,_⟩ := (mem_originalMovingGoodBin AC Cuts hg X S l R (I i) γ).mp hγ
    exact ⟨hMem,hWin⟩
  refine moving_edge_mixed_loss_eq_rejected_tuple_card T X S I hI C hC ?_ α
  intro i j γ hγ β hβ hne
  obtain ⟨_,hγMem,hγGood⟩ := (mem_originalMovingGoodBin AC Cuts hg X S l R (I i) γ).mp hγ
  exact originalMovingPantsGood_disjoint AC Cuts hg X S l R hR
    ⟨γ,hγMem⟩ ⟨β,(hC j β hβ).1⟩ hγGood hne

end WP.V5.Stage1.LiteralCutTransplant
