import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPairPrescribe

/-! Construct simultaneous cuts according to arbitrary disjoint labels. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open Set Function
open scoped UpperHalfPlane MatrixGroups
open Leading Leading.Fixed Leading.Fixed.Trinion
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

open Graft Physical.Surgery WP.V5.Local.BasedCarrier
open scoped ENNReal
namespace PairList

variable {S : Fixed}
local notation "Γ" => S.Source.val


attribute [local instance] Graft.disc Graft.free

open WP.V5.Local.Statements
open Sweep Cutting WP.Analysis.DifferentialPolynomials
variable {g n : ℕ}

set_option maxHeartbeats 1050000 in
-- Definitional equalities of cut profiles are checked for each component of the conjunction.
theorem prescribe (hg : 3 ≤ g) (hn : 0 < n) (q : List (Fin n × ℝ))
    (hr : rectangle q) (hd : (q.map Prod.fst).Nodup)
    (S : Fixed) (hs : S.g = g) (L : Fin n → ℝ)
    (hz : ∀ l ∈ q.map Prod.fst, L l = 0)
    (hp : (List.ofFn S.L).Perm (padded L q.length)) (A : Pairs S (q.map Prod.snd).length) :
    ∃ B, DisjointEvent S (q.map Prod.snd) B ∧ Evaluates S B g q ∧
      Recognizes S (q.map Prod.snd) B A := by
  induction q generalizing S L with
  | nil =>
    refine ⟨univ,.nil _,terminal hn _ hs,?_⟩
    exact fun _ _ => ⟨fun _ k => Fin.elim0 k,fun _ => mem_univ _⟩
  | cons a q ih =>
    obtain ⟨k,r⟩ := a
    rw [List.map_cons] at hd hz
    have hl : L k = 0 := hz _ (.head _)
    have hp' := hp.trans (source_perm q.length hl)
    let T := rest L k q.length
    change Pairs S (r :: q.map Prod.snd).length at A
    let i := (A (0, false)).val
    let j := (A (0, true)).val
    have hi : S.L i = 0 := (A (0, false)).property
    have hj : S.L j = 0 := (A (0, true)).property
    have hab : A (0, true) ≠ A (0, false) := A.injective.ne (by simp)
    have hne : j ≠ i := fun e => hab (Subtype.ext e)
    have hd' : 0 < pantsDimension S.g S.n := by unfold pantsDimension; omega
    obtain ⟨w,h⟩ := choose_ends (S := S) hd' i j hne
    have ha := h.root h.realized.some
    have hb := h.other h.realized.some
    obtain ⟨Y⟩ := (based_at h.realized.some ha (Or.inl (cusp _ ⟨_,hb⟩)) (by decide)).polar
    let K := Y.cut
    obtain ⟨B,hB⟩ := boundary hp' hi hj hne
    have h' : Ends S i (B.get (slot T)).val w := by rwa [hB]
    obtain ⟨P,hP⟩ := h'.schedule B (slot T) K
    have hc := hP.root
    have hx := shape K P h hc hp' hi hj (positiveOnes 1)
    have hm := hx.2.trans (child_perm L k q.length 1).symm
    have hdq := (List.nodup_cons.mp hd).2
    have hr' : 0 < r ∧ r ≤ 1 / 2 ∧ r ≤ ShortExit.bound := hr _ (.head _)
    let M := (has_markings
      (classicalLift (Deck S.Source.val) S.Source.val.property.2) K P).some
    have hrq : rectangle q := fun z hz => hr z (.tail _ hz)
    have hcard := count_remaining (T := retained K P) hp' hx.2
    obtain ⟨A',hh⟩ := prescribe_tail K P M (r := r) (q := q.map Prod.snd) A h hc
      (hg.trans_eq hs.symm) (small q hrq) hr'.2.1 hcard
    obtain ⟨D,hD,heD,hA'⟩ := ih hrq hdq (retained K P) (hx.1.trans hs)
      (update L k 1) (update_zero (q := q) hd hz 1) hm A'
    exact ⟨graft w r (link K P M) D,
      .cons h hi hj hr'.1 hr'.2.2 K P hc M hD,
      evaluate_cons K P hi hj h hr'.1 hr'.2.2 hc Y.supported M hD heD hd,hh D hA'⟩

end PairList

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
