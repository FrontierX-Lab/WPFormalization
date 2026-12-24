import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalTypedCarrierIntegral
import Papers.WP.Proof.Local.ActualFillingAreaCap.Record
import Papers.WP.Proof.Local.CutSlot.Exterior

/-! The exact finite exhaustion of the actual nonsimple orbital count by original filling types. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w
namespace WP.V5.Spectral.TypedCarrier

open Set MeasureTheory WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.V5.BoundedCodes WP.V5.OrbitalPartition WP.V5.OrbitalWindow WP.V5.CarrierRootedCut
open WP.V5.Stage1.OriginalMarkedCut WP.Critical.CutGraphData WP.V5.Local.CutSlot
open WP.V5.Stage1.TrueCutRecording WP.V5.CutComponentFamily WP.V5.CutFullSupport
open WP.Geometry.HyperbolicCusps
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W₀ : ClassicalWPSource SB) {g n : ℕ}

open scoped _root_.Classical in
private def recordPieceAt {B : BorderedGeometry.{u, w}} {hb : B.surface.domain = univ}
    {l : SL2Lift (sourceDeck B.surface)} {beta : Fin n ≃ ParabolicCuspClass l.group}
    (q : StarRecord B hb l beta) := recordPiece B hb l q.catalogue q.simple q.disjoint beta q.root

open scoped _root_.Classical in
private def recordOrbital {B : BorderedGeometry.{u, w}} {hb : B.surface.domain = univ}
    {l : SL2Lift (sourceDeck B.surface)} {beta : Fin n ≃ ParabolicCuspClass l.group}
    (q : StarRecord B hb l beta) (f : ℝ → ℝ) (T : ℝ) : ℝ := orbitalAtPiece (recordPieceAt q) f T

set_option maxHeartbeats 0 in
-- The proof identifies the original representatives and their carrier types.
open scoped _root_.Classical in
include W₀ in
/-- Every physical record contributing below the exact closed-carrier
threshold has a unique printed type. The threshold is used only to exclude
the actual one-component cut, so self-pairings and all cusps are retained. -/
private theorem active_record_has_printed_type (hst : Stable g n)
    (X : G.Moduli g n (fun _ => 0))
    (beta : Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (f : ℝ → ℝ) (T : ℝ) (hThreshold : T < Real.pi * ((g : ℝ) - 1 + (n : ℝ) / 2))
    (q : StarRecord (A.model g n X) (hcA g n X) (chosenSourceLift (A.model g n X).surface) beta)
    (hActive : recordOrbital q f T ≠ 0) :
    ∃ t : HuangCarrierTypes T, originalCarrierRecordMatches (A.model g n X) (hcA g n X)
      (chosenSourceLift (A.model g n X).surface) beta q t.val.1 t.val.2.1 t.val.2.2 := by
  let B := A.model g n X
  let hb := hcA g n X
  let l := chosenSourceLift B.surface
  let κ := nativeEdges B hb l q.catalogue
  let hi := nativeEdges_injective B hb l q.catalogue
  let hs := nativeEdges_simple B hb l q.catalogue q.simple
  let hd := nativeEdges_disjoint B hb l q.catalogue q.disjoint
  let D := recordDescriptor B hb l q.catalogue q.simple q.disjoint beta
  let Q := recordPieceAt q
  have hA := SB.regularity g n hst X
  have hComp : 1 < D.components := by
    by_contra! hC
    have hE : (Finset.univ : Finset (Fin D.components)) = {q.root} := by
      ext c
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Fin.eq_of_val_eq
      have hc := c.isLt
      have hr := q.root.isLt
      change q.root.val < D.components at hr
      omega
    have hP := WP.V5.Stage1.OriginalMarkedCut.area_partition B hb l κ hi hs hd beta
    change B.surface.area univ = ∑ c : Fin D.components,
      (pieceAt B hb l κ hi hs hd beta c).model.surface.area univ at hP
    rw [hE, Finset.sum_singleton] at hP
    change B.surface.area univ = Q.model.surface.area univ at hP
    have hE := B.euler_eq
    change B.negativeEuler + 2 = 2 * B.genus + B.cusps + B.boundaries at hE
    rw [(A.topology g n X).1, (A.topology g n X).2, A.cusped g n X] at hE
    have hE' : (B.negativeEuler : ℝ) + 2 = 2 * (g : ℝ) + (n : ℝ)
      := by exact_mod_cast (show B.negativeEuler + 2 = 2 * g + n by omega)
    have hLarge : 4 * T < (Q.model.surface.area univ).toReal := by
      rw [← hP, B.gauss_bonnet, ENNReal.toReal_ofReal (by positivity)]
      nlinarith only [hThreshold, hE', Real.pi_pos]
    exact hActive (WP.V5.FillingAreaCap.record_orbital_zero_of_large_area W₀ B hb hA l beta
      q f T hLarge)
  have hD := WP.V5.Stage1.OriginalMarkedCut.cut_connected B hb l κ hi hs hd beta
  change D.ConnectedWithin Finset.univ at hD
  have hGen := pieceAt_genus B hb l κ hi hs hd beta q.root
  have hCusp := pieceAt_cusps B hb l κ hi hs hd beta q.root
  have hSlot := pieceAt_boundaries B hb l κ hi hs hd beta q.root
  change Q.model.genus = D.genus q.root at hGen
  change Q.model.cusps = WP.Critical.CutGraphData.cuspCount D q.root at hCusp
  change Q.model.boundaries = degree D q.root at hSlot
  have hK : 1 ≤ Q.model.boundaries := by
    have hDiff : ∃ c : Fin D.components, c ≠ q.root := by
      by_contra! hNo
      have hSub : Subsingleton (Fin D.components) := ⟨fun x y => (hNo x).trans (hNo y).symm⟩
      have h := Fintype.card_le_one_iff_subsingleton.mpr hSub
      simp only [Fintype.card_fin] at h
      omega
    obtain ⟨c, hc⟩ := hDiff
    let E : Fin (degree D q.root) ≃ CarrierSide D q.root := (Fintype.equivFin _).symm
    obtain ⟨i, _⟩ := outside_slot_exists D q.root E q.allIncident hD c hc
    rw [hSlot]
    have hp := i.isLt
    omega
  have hStable := WP.V5.Stage1.OriginalMarkedCut.cut_stable B hb l κ hi hs hd beta q.root
  change Stable (D.genus q.root) (D.boundaryCount q.root) at hStable
  have hSt : Stable Q.model.genus (Q.model.cusps + Q.model.boundaries) := by
    rw [hGen, hCusp, hSlot, ← boundaryCount_eq]
    exact hStable
  obtain ⟨α, hα, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hActive
  have hαf : FullFilling Q.model Q.boundary α := (Finset.mem_filter.mp hα).2
  have hαt : Q.model.curves.length α ≤ T :=
    (Q.model.curves.mem_short T α).mp (Finset.mem_filter.mp hα).1
  have hχ := WP.V5.FillingAreaCap.record_fullFilling_complexity_le W₀ B hb hA l beta q α hαf
  have hχT : Q.model.negativeEuler ≤ ⌊2 * T / Real.pi⌋₊ := Nat.le_floor
    (hχ.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hαt (by norm_num))
      Real.pi_pos.le))
  have hNum : carrierComplexity Q.model.genus Q.model.cusps Q.model.boundaries
    = Q.model.negativeEuler := by
    have h := Q.model.euler_eq
    unfold carrierComplexity
    omega
  have h₀ := Q.model.euler_eq
  let t : HuangCarrierTypes T :=
    ⟨(⟨Q.model.genus, by omega⟩, ⟨Q.model.cusps, by omega⟩, ⟨Q.model.boundaries, by omega⟩),
      hK, hSt, by rw [hNum]; exact hχT⟩
  exact ⟨t, hComp, rfl, rfl, rfl⟩

open scoped _root_.Classical in
private theorem printed_record_type_unique {B : BorderedGeometry.{u, w}}
  {hb : B.surface.domain = univ}
    {l : SL2Lift (sourceDeck B.surface)} {beta : Fin n ≃ ParabolicCuspClass l.group}
    (q : StarRecord B hb l beta) {T : ℝ} (s t : HuangCarrierTypes T)
    (hs : originalCarrierRecordMatches B hb l beta q s.val.1 s.val.2.1 s.val.2.2)
    (ht : originalCarrierRecordMatches B hb l beta q t.val.1 t.val.2.1 t.val.2.2) : s = t := by
  apply Subtype.ext
  exact Prod.ext (Fin.ext (hs.2.1.symm.trans ht.2.1))
    (Prod.ext (Fin.ext (hs.2.2.1.symm.trans ht.2.2.1)) (Fin.ext (hs.2.2.2.symm.trans ht.2.2.2)))

set_option maxHeartbeats 0 in
-- The proof identifies the original representatives and their carrier types.
open scoped _root_.Classical in
/-- Whole signed nonsimple sum below the original strict cutoff, as the
finite sum of the original fixed-type contributions on the same surface. -/
theorem actual_nonsimple_orbital_eq_printed_types (hst : Stable g n)
    (f : ℝ → ℝ) (T : ℝ) (hThreshold : T < Real.pi * ((g : ℝ) - 1 + (n : ℝ) / 2))
    (X : G.Moduli g n (fun _ => 0)) :
    nonsimpleOrbital (A.model g n X) f T =
      ∑ t : HuangCarrierTypes T,
        originalWPFixedCarrierOrbital A hcA W₀ hst t.val.1 t.val.2.1 t.val.2.2 f T X := by
  let B := A.model g n X
  let hb := hcA g n X
  let l := chosenSourceLift B.surface
  let beta := Classical.choose (WP.V5.SourceCuspLabels.exists_actual_source_cusp_labels A
    hcA W₀ g n hst)
  obtain ⟨_, _, r, _, _, hPart⟩ := WP.V5.CutFillingPrimitive.exists_nonsimple_record_partition
    W₀ B hb (SB.regularity g n hst X) l (beta X)
  let S := ((B.curves.short T).subtype (fun γ => ¬ SimpleTrace B γ)).image r
  let typed (q : StarRecord B hb l (beta X)) (t : HuangCarrierTypes T) :=
    originalCarrierRecordMatches B hb l (beta X) q t.val.1 t.val.2.1 t.val.2.2
  let score (q : StarRecord B hb l (beta X)) := recordOrbital q f T
  have hSum (q : StarRecord B hb l (beta X)) :
      (∑ t : HuangCarrierTypes T, if typed q t then score q else 0) = score q := by
    by_cases hz : score q = 0
    · simp [hz]
    · obtain ⟨t, ht⟩ := active_record_has_printed_type A hcA W₀ hst X (beta X) f T hThreshold q hz
      rw [Finset.sum_eq_single t, ite_eq_left ht]
      · intro u _ hne
        exact ite_eq_right (fun hu => hne (printed_record_type_unique q u t hu ht))
      · exact fun h => (h (Finset.mem_univ t)).elim
  have hFixed (t : HuangCarrierTypes T) : originalWPFixedCarrierOrbital A hcA W₀ hst
      t.val.1 t.val.2.1 t.val.2.2 f T X = ∑ q ∈ S, if typed q t then score q else 0 := by
    change (∑' q : StarRecord B hb l (beta X), if typed q t then score q else 0) = _
    apply tsum_eq_sum
    intro q hq
    have h0 : score q = 0 := (hPart T f).2 q hq
    simp only [h0, ite_self]
  calc
    _ = ∑ q ∈ S, score q := (hPart T f).1
    _ = ∑ q ∈ S, ∑ t : HuangCarrierTypes T, if typed q t then score q else 0 :=
      Finset.sum_congr rfl (fun q _ => (hSum q).symm)
    _ = ∑ t : HuangCarrierTypes T, ∑ q ∈ S, if typed q t then score q else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun t _ => (hFixed t).symm)

end WP.V5.Spectral.TypedCarrier
