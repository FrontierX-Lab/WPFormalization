import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinGraftEvaluation

/-! One actual graft computes the next box with the selected cuff opened. -/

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
namespace Graft

open scoped ENNReal

variable {S : Fixed} {w : S.Words} (K : NeckCut S 1 w)
open MeasureTheory Filter
local notation "ℓ" => classicalLift (Deck S.Source.val) S.Source.val.property.2
attribute [local instance] disc free


open Sweep Cutting WP.Analysis.DifferentialPolynomials
variable (P : Enumeration K.extend.D 1) {i j : Fin S.n} {T : List ℝ}
    {g n : ℕ} {R : ℝ} {l : Fin n} {q : List (Fin n × ℝ)}

local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory

theorem move_perm (hi : S.L i = 0) (hj : S.L j = 0) (h : Ends S i j w)
    (hc : P.index P.root = K.extend.D.cuspVertex i)
    (U : Profile S) (L : Fin n → ℝ) (hl : L l = 0) (k : ℕ)
    (hp : (List.ofFn U.L).Perm (padded L (k + 1))) (x : PositiveLengths 1) :
    (List.ofFn (move K U P x).L).Perm (padded (update L l (x.val 0)) k) := by
  have he := shape (changeCut K U) P (change_ends U h) hc
    (hp.trans (source_perm k hl)) ((U.mask _).mp hi) ((U.mask _).mp hj) x
  exact he.2.trans (child_perm L l k _).symm

theorem put_pos (t : ℝ) (ht : 0 < t) : (LengthView.one.put t).val 0 = t := by
  let x : PositiveLengths 1 := ⟨fun _ => t,fun _ => ht⟩
  exact congrArg (fun z : PositiveLengths 1 => z.val 0) (LengthView.one.put_read x)

theorem update_zero {L : Fin n → ℝ}
    (hd : (l :: q.map Prod.fst).Nodup)
    (hz : ∀ k ∈ l :: q.map Prod.fst, L k = 0) (t : ℝ) :
    ∀ k ∈ q.map Prod.fst, update L l t k = 0 := by
  intro k hk
  have he : k ≠ l := fun e => (List.nodup_cons.mp hd).1 (e ▸ hk)
  rw [update_of_ne he]
  exact hz _ (.tail _ hk)


theorem evaluate_cons (hi : S.L i = 0) (hj : S.L j = 0) (h : Ends S i j w)
    (hr : 0 < R) (hR : R ≤ ShortExit.bound)
    (hc : P.index P.root = K.extend.D.cuspVertex i)
    (u : ∀ D : K.Completion, (K.selected D).Supported)
    (M : Placement K P) {B : Tests (retained K P)}
    (hB : DisjointEvent (retained K P) (q.map Prod.snd) B)
    (he : Evaluates (retained K P) B g q) (hd : (l :: q.map Prod.fst).Nodup) :
    Evaluates S (graft w R (link K P M) B) g ((l,R)::q) := by
  intro U L hz hp
  have hl : L l = 0 := hz _ (.head _)
  let f (t : ℝ) := boxIntegral ((V) g n) q (update L l t)
  have hf : Continuous f := (box_cont (by unfold boundaryVolumeModel; fun_prop) q).comp
    ((cont_update l).comp (continuous_const.prodMk continuous_id))
  refine (congrArg ENNReal.toReal (moved K P U hi hj h hR hc u M hB)).trans ?_
  rw [boxIntegral]
  have fin (Y : Fixed) (C : Tests Y) : actual Y C ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono (subset_univ (event C)))
    rw [Y.measure_volume]
    exact actualWPModuliMeasure_finite _ _ _ Y.hs Y.hp
  refine compute hr f hf _ (fun _ _ => fin _ _) ?_
  intro t ht
  have hm := move_perm K P hi hj h hc U L hl q.length hp (LengthView.one.put t)
  rw [put_pos t ht.1] at hm
  exact he _ _ (update_zero (q := q) hd hz t) hm

end Graft

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
