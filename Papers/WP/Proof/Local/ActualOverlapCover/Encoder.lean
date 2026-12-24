import Papers.WP.Proof.Local.ActualOverlapCover.Witness

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.OverlapCover
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.FixedTuple WP.V5.Local.CosetUnfolding
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.BoundedCarrierCount
open WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.BoundedCodes
open WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (SP : SupportingPieceClassics B hc)

/-- The two normalized readouts on the actual preassigned record group. -/
def codeReadout {R : ℝ} {j : ℕ} (z w : PSL2) (c : PairCode B hc h l beta SP R j) :
    (Fin j→PSL2)×(Fin j→PSL2):=
  ((fun i=>((c.2.1.out : PSL2)⁻¹*z)⁻¹*(c.2.2.2.1.val i : PSL2)*
      ((c.2.1.out : PSL2)⁻¹*z)),
    (fun i=>((c.2.2.1.out : PSL2)⁻¹*w)⁻¹*(c.2.2.2.2.val i : PSL2)*
      ((c.2.2.1.out : PSL2)⁻¹*w)))

/-- The positive code weight uses both true windows and both actual core
collars, retaining all ordered tuples and both independent root frames. -/
def activeCodeWeight {R : ℝ} {j : ℕ} (z w : PSL2)
    (F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞) (c : PairCode B hc h l beta SP R j) : ℝ≥0∞:=
  if codeActive B hc h l beta SP z w c then
    F (codeReadout B hc h l beta SP z w c).1 (codeReadout B hc h l beta SP z w c).2 else 0

/-- A code is selected only AFTER the original overlap pair. We make no
measurability or equivariance claim about this proof-local selection. -/
def encodeSourcePair (R : ℝ) (j : ℕ) (hj : 1≤j) (z w : PSL2)
    (p : SourcePair B hc h SP R j z w) : PairCode B hc h l beta SP R j:=
  (original_overlap_pair_has_active_code B hc h l beta SP R j hj z w p).choose

theorem encodeSourcePair_spec (R : ℝ) (j : ℕ) (hj : 1≤j) (z w : PSL2)
    (p : SourcePair B hc h SP R j z w) :
    codeTuplePair B hc h l beta SP (encodeSourcePair B hc h l beta SP R j hj z w p)=
      ((fun i=>(p.val.1.val i : PSL2)),(fun i=>(p.val.2.val i : PSL2))) ∧
    codeActive B hc h l beta SP z w (encodeSourcePair B hc h l beta SP R j hj z w p):=
  (original_overlap_pair_has_active_code B hc h l beta SP R j hj z w p).choose_spec

/-- Literal reconstruction proves injection. Neither uniqueness of the
chosen support nor a measurable carrier-selection principle is used. -/
theorem encodeSourcePair_injective (R : ℝ) (j : ℕ) (hj : 1≤j) (z w : PSL2) :
    Function.Injective (encodeSourcePair B hc h l beta SP R j hj z w):=by
  intro p q he
  have hp:=(encodeSourcePair_spec B hc h l beta SP R j hj z w p).1
  have hq:=(encodeSourcePair_spec B hc h l beta SP R j hj z w q).1
  rw [he] at hp
  have hh:=hp.symm.trans hq
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    funext i
    apply Subtype.ext
    exact congrFun (congrArg Prod.fst hh) i
  · apply Subtype.ext
    funext i
    apply Subtype.ext
    exact congrFun (congrArg Prod.snd hh) i

/-- Both reconstructed readouts are EXACT original-frame readouts, even
for arbitrary joint tests with no conjugation-invariance hypothesis. -/
theorem codeReadout_eq_original {R : ℝ} {j : ℕ} (z w : PSL2)
    (c : PairCode B hc h l beta SP R j) :
    codeReadout B hc h l beta SP z w c=
      ((fun i=>z⁻¹*(codeTuplePair B hc h l beta SP c).1 i*z),
        (fun i=>w⁻¹*(codeTuplePair B hc h l beta SP c).2 i*w)):=by
  apply Prod.ext
  · funext i
    change (((c.2.1.out : PSL2)⁻¹*z)⁻¹*(c.2.2.2.1.val i : PSL2)*
      ((c.2.1.out : PSL2)⁻¹*z))=z⁻¹*((c.2.1.out : PSL2)*
      (c.2.2.2.1.val i : PSL2)*(c.2.1.out : PSL2)⁻¹)*z
    group
  · funext i
    change (((c.2.2.1.out : PSL2)⁻¹*w)⁻¹*(c.2.2.2.2.val i : PSL2)*
      ((c.2.2.1.out : PSL2)⁻¹*w))=w⁻¹*((c.2.2.1.out : PSL2)*
      (c.2.2.2.2.val i : PSL2)*(c.2.2.1.out : PSL2)⁻¹)*w
    group

theorem encoded_weight_eq_original (R : ℝ) (j : ℕ) (hj : 1≤j) (z w : PSL2)
    (F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞) (p : SourcePair B hc h SP R j z w) :
    activeCodeWeight B hc h l beta SP z w F (encodeSourcePair B hc h l beta SP R j hj z w p)=
      F (readTuple (sourceGroup B.surface h) j z p.val.1)
        (readTuple (sourceGroup B.surface h) j w p.val.2):=by
  obtain ⟨hr,ha⟩:=encodeSourcePair_spec B hc h l beta SP R j hj z w p
  simp only [activeCodeWeight,ha,ite_true]
  rw [codeReadout_eq_original,hr]
  rfl

/-- The ORIGINAL overlap sum is pointwise dominated by a sum on actual
bounded carriers, TWO literal cosets and ordered record tuples. The encoder
is used only for this countable/nonnegative summation injection. -/
theorem original_overlap_sum_le_actual_code_sum (R : ℝ) (j : ℕ) (hj : 1≤j) (z w : PSL2)
    (F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞) :
    (∑'p : SourcePair B hc h SP R j z w,
      F (readTuple (sourceGroup B.surface h) j z p.val.1)
        (readTuple (sourceGroup B.surface h) j w p.val.2))≤
      ∑'c : PairCode B hc h l beta SP R j,activeCodeWeight B hc h l beta SP z w F c:=by
  calc
    _=∑'p : SourcePair B hc h SP R j z w,
        activeCodeWeight B hc h l beta SP z w F (encodeSourcePair B hc h l beta SP R j hj z w p):=by
      apply tsum_congr
      intro p
      exact (encoded_weight_eq_original B hc h l beta SP R j hj z w F p).symm
    _≤_:=ENNReal.tsum_comp_le_tsum_of_injective
      (encodeSourcePair_injective B hc h l beta SP R j hj z w) _

end WP.V5.Stage1.OverlapCover
