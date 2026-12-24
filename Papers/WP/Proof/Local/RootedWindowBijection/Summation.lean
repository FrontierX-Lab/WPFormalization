import Papers.WP.Proof.Local.RootedWindowBijection.Bijection
import Papers.WP.Proof.Local.ActualWindowRecords.PhysicalAverage

/-! Full actual ordered-root reindexing and the original physical carrier
NN sum, with exact edge r! normalization and internally proved finite
R,j-only cut-order range. No orbit tag or desired bound field is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.RootedWindows
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.CutSupport WP.V5.NativeRootBudget
open WP.V5.ActualSupportFunctor
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance sumDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance sumFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n r:ℕ} (beta:Fin n≃ParabolicCuspClass l.group) {W:ℝ}
  (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞)

/-- Literal actual full-support fibre of the given original ordered cut
and its given actual all-edge-star root. -/
def orderedRootNN (a:OrderedRoot B hc l beta r W) : ℝ≥0∞:=
  actualFibre R j f (actualComponentCoreGroup B hc h l (nativeTuple B hc l a.1)
    (nativeTuple_injective B hc l a.1) (nativeTuple_simple B hc l a.1)
    (nativeTuple_disjoint B hc l a.1) beta a.2.val)

theorem orderedRootNN_from (a:UnlabelledWindow B hc l beta r W) :
    orderedRootNN B hc h l beta R j f (fromUnlabelled B hc l beta a)=
      starFibre B hc l beta h R j f a.1 :=
  actual_window_nn_over_record B hc h l beta a.1 a.2.val a.2.property R j f

theorem orderedRootNN_to (a:OrderedRoot B hc l beta r W) :
    orderedRootNN B hc h l beta R j f a=
      starFibre B hc l beta h R j f (toUnlabelled B hc l beta a).1 := by
  have he:=congrArg (orderedRootNN B hc h l beta R j f)
    (fromUnlabelled_toUnlabelled B hc l beta a)
  exact he.symm.trans (orderedRootNN_from B hc h l beta R j f (toUnlabelled B hc l beta a))

/-- The global reindex includes EVERY actual ordered root and every
actual record/window equality fibre; both inverse maps are proved. -/
theorem actual_ordered_root_tsum :
    (∑'a:OrderedRoot B hc l beta r W,orderedRootNN B hc h l beta R j f a)=
      ∑'q:StarRecord B hc l beta,∑'_s:{s:Window B r W//windowCatalogue B s=q.catalogue},
        starFibre B hc l beta h R j f q := by
  calc
    _=∑'a:OrderedRoot B hc l beta r W,starFibre B hc l beta h R j f
        (toUnlabelled B hc l beta a).1:=tsum_congr (orderedRootNN_to B hc h l beta R j f)
    _=∑'a:UnlabelledWindow B hc l beta r W,starFibre B hc l beta h R j f a.1:=
      (actualRootedWindowEquiv B hc l beta (r:=r) (W:=W)).tsum_eq
        (fun a:UnlabelledWindow B hc l beta r W=>starFibre B hc l beta h R j f a.1)
    _= _ := ENNReal.tsum_sigma' _

/-- A fixed-r equality fibre is empty unless it has r actual edges and is
short; in the contributing case its size is EXACTLY r!, not a field. -/
theorem fixed_order_record_window_sum (q:StarRecord B hc l beta) :
    (∑'_s:{s:Window B r W//windowCatalogue B s=q.catalogue},starFibre B hc l beta h R j f q)=
      if q.catalogue.card=r ∧ q.catalogue⊆B.curves.short W then
        (r.factorial:ℝ≥0∞)*starFibre B hc l beta h R j f q else 0 := by
  by_cases he:q.catalogue.card=r ∧ q.catalogue⊆B.curves.short W
  · rw [ite_eq_left he,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ←Nat.card_eq_fintype_card]
    have hcard:=actual_window_catalogue_fibre_card B
      ⟨q.catalogue,he.2,q.simple,q.disjoint⟩ he.1
    rw [hcard]
  · let : IsEmpty {s:Window B r W//windowCatalogue B s=q.catalogue}:=⟨by
      intro s
      apply he
      constructor
      · exact (congrArg Finset.card s.property).symm.trans (windowCatalogue_card B s.val)
      · rw [←s.property]
        exact window_catalogue_short B s.val⟩
    rw [ite_eq_right he]
    simp

variable (SP:SupportingPieceClassics B hc) (hR:0≤R) (hf:Measurable f)

include SP hR hf in
/-- The universal actual perimeter window removes the shortlist condition
for EVERY actual record, by proving its fibre zero when it fails. -/
theorem universal_ordered_root_tsum :
    (∑'a:OrderedRoot B hc l beta r (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)),
      orderedRootNN B hc h l beta R j f a)=
      (r.factorial:ℝ≥0∞)*∑'q:StarRecord B hc l beta,
        if q.catalogue.card=r then starFibre B hc l beta h R j f q else 0 := by
  rw [actual_ordered_root_tsum,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro q
  rw [fixed_order_record_window_sum]
  by_cases hcard:q.catalogue.card=r
  · by_cases hshort:q.catalogue⊆B.curves.short (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))
    · simp only [hcard,hshort,and_self,ite_true]
    · have hz:starFibre B hc l beta h R j f q=0:=by
        by_contra hn
        exact hshort (contributing_record_short B hc h l beta q SP R hR j f hf hn)
      simp only [hcard,hshort,and_false,ite_false,ite_true,hz,mul_zero]
  · simp only [hcard,false_and,ite_false,mul_zero]

include hR hf in
/-- FULL original physical carrier NN sum equals the sum over actual
ordered cuts and ALL their actual star roots, with exact edge r! weight.
No extra box, topology budget or alternate-record premise remains. -/
theorem original_carriers_eq_all_ordered_roots :
    (∑'Y:CarrierImage B hc SP,physicalCarrierFibre B hc h SP R j f Y)=
      ∑'r:ℕ,(r.factorial:ℝ≥0∞)⁻¹*
        ∑'a:OrderedRoot B hc l beta r (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)),
          orderedRootNN B hc h l beta R j f a := by
  have havg (s:ℕ) :
      (s.factorial:ℝ≥0∞)⁻¹*(∑'a:OrderedRoot B hc l beta s (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)),
        orderedRootNN B hc h l beta R j f a)=
      ∑'q:StarRecord B hc l beta,if q.catalogue.card=s then starFibre B hc l beta h R j f q else 0 := by
    rw [universal_ordered_root_tsum B hc h l beta R j f SP hR hf,
      ←mul_assoc,ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero s)
        (by exact ENNReal.natCast_ne_top _),one_mul]
  rw [tsum_physical_carriers_eq_star_records B hc h l beta SP R hR j f hf]
  calc
    _=∑'q:StarRecord B hc l beta,∑'s:ℕ,
        if q.catalogue.card=s then starFibre B hc l beta h R j f q else 0:=by
      apply tsum_congr
      intro q
      simp
    _=∑'s:ℕ,∑'q:StarRecord B hc l beta,
        if q.catalogue.card=s then starFibre B hc l beta h R j f q else 0:=ENNReal.tsum_comm
    _= _ := tsum_congr (fun s=>(havg s).symm)

include SP hR hf in
theorem actual_ordered_root_zero_above_cap (s:ℕ) (hs:rootCap R j+2<s) :
    (∑'a:OrderedRoot B hc l beta s (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)),
      orderedRootNN B hc h l beta R j f a)=0 := by
  rw [universal_ordered_root_tsum B hc h l beta R j f SP hR hf]
  have hz:(∑'q:StarRecord B hc l beta,
      if q.catalogue.card=s then starFibre B hc l beta h R j f q else 0)=0:=by
    apply ENNReal.tsum_eq_zero.mpr
    intro q
    by_cases hq:q.catalogue.card=s
    · rw [ite_eq_left hq]
      by_contra hn
      have hbound:=nonzero_star_edge_count B hc h l beta R hR j f hf q hn
      omega
    · exact ite_eq_right hq
  rw [hz,mul_zero]

include hR hf in
/-- The actual cut-order sum is genuinely finite, with an R,j-only bound
selected before the ambient genus and cusp count. Endpoints r=0/R=0 stay. -/
theorem original_carriers_eq_finite_ordered_roots :
    (∑'Y:CarrierImage B hc SP,physicalCarrierFibre B hc h SP R j f Y)=
      ∑s∈Finset.range (rootCap R j+3),(s.factorial:ℝ≥0∞)⁻¹*
        ∑'a:OrderedRoot B hc l beta s (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)),
          orderedRootNN B hc h l beta R j f a := by
  rw [original_carriers_eq_all_ordered_roots B hc h l beta R j f SP hR hf]
  apply tsum_eq_sum
  intro s hs
  have hlarge:rootCap R j+2<s:=by
    have hnot:¬s<rootCap R j+3:=by simpa only [Finset.mem_range] using hs
    omega
  rw [actual_ordered_root_zero_above_cap B hc h l beta R j f SP hR hf s hlarge,mul_zero]

end WP.V5.RootedWindows
