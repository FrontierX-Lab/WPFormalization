import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginIndexedRedJoin
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourWindowTurnSum
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginAngularTimeWindow

/-! Add the true physical strip areas of the complete original visits
in a normalized contour interval. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators unitInterval
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry CyclicReroot FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation

/-- The signed angular weight of an actual successive pair of visits. -/
def finiteOriginIndexedTurnWeight {t : StrictFiniteTree 0} {R : FiniteRealization t.val}
    {x : ℕ → ℝ} (rows : (i : Fin (finiteContourOppositeVisits t.val).length) →
      FiniteOriginIndexedRedVisit t R (finiteOppositeVisitAt t.val i) (x i.val) (x (i.val+1)))
    (i : ℕ) : ℝ :=
  if h : i+1 < (finiteContourOppositeVisits t.val).length then
    (rows ⟨i,lt_trans (Nat.lt_succ_self _) h⟩).turn (rows ⟨i+1,h⟩)
  else 0

/-- The angular bounds on consecutive actual strip rows give the
source area-time lower bound on every full interval, on that same
original physical surface and using only its original area. -/
theorem actual_finite_indexed_complete_strip_area_lower
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves)
    (f : StrictFiniteTree 0 → ContourCornerTag → ℝ)
    (hf : Measurable (fun p : StrictFiniteTree 0 × ContourCornerTag => f p.1 p.2))
    (hF0 : f t none = 0) :
    let D := (finiteContourOppositeVisits t.val).length
    let x := liftContourAbscissas (finiteOriginIndexedVisitPhase f t)
    let R := F.realize t
    x D = 1 →
    ∀ (rows : (i : Fin D) →
          FiniteOriginIndexedRedVisit t R (finiteOppositeVisitAt t.val i) (x i.val) (x (i.val+1))),
    let w := finiteOriginIndexedTurnWeight rows
    (∀ i, 0 ≤ w i) →
    (∀ p i, treeAfter (decode t.val.1 t.val.2) p = some .nil →
      (finiteContourOppositeVisits t.val)[i]? = some (p,true) →
      (finiteContourOppositeVisits t.val)[i+1]? = some (p,false) →
      Real.pi ≤ w i) →
    (∀ p ab (L R' : AngleTree) i j k, treeAfter (decode t.val.1 t.val.2) p = some (.node ab L R') →
      (finiteContourOppositeVisits t.val)[i]? = some (p,true) →
      (finiteContourOppositeVisits t.val)[i+1]? = some (p++[true],true) →
      (finiteContourOppositeVisits t.val)[j]? = some (p++[true],false) →
      (finiteContourOppositeVisits t.val)[j+1]? = some (p++[false],true) →
      (finiteContourOppositeVisits t.val)[k]? = some (p++[false],false) →
      (finiteContourOppositeVisits t.val)[k+1]? = some (p,false) →
      Real.pi ≤ w i + w j + w k) →
    let time (p : StrictFiniteTree 0 × ℍ) := developedContourTime (finiteOriginIndexedContourAbscissa f p.1)
      (((finiteOriginUnitFrame p.1 (F.realize p.1))⁻¹) • finiteOriginLift F p).re
    let raw := fullAreaContourTimeKernel (finiteCofiniteGroup F) (measurable_finiteCofiniteGroup F) time
    ∀ s u : I, (u:ℝ)-(s:ℝ) -
      (16*(contourStackHeight (decode t.val.1 t.val.2):ℝ)+3)/(2*(t.val.1.numLeaves:ℝ)) ≤
        (raw t).real (Icc s u) := by
  classical
  intro D x R hPeriod rows w hPos hFold hCubic time raw s u
  let a₀ := ⌈(D:ℝ)*(s:ℝ)⌉₊
  let b₀ := ⌊(D:ℝ)*(u:ℝ)⌋₊
  let k := b₀-a₀-1
  let N := (t.val.1.numLeaves:ℝ)
  let H := (contourStackHeight (decode t.val.1 t.val.2):ℝ)
  let vertex (i : Fin k) := finiteOppositeTurnVertex t.val (a₀+i.val)
  have hD : 0 < D := finiteContourOppositeVisits_length_pos t.val
  have hDR : (0:ℝ) < D := Nat.cast_pos.mpr hD
  have hNx : 0 < N := Nat.cast_pos.mpr t.val.1.numLeaves_pos
  have hx : StrictMono x := strictMono_liftContourAbscissas _
  have hX0 : x 0 = 0 := (finiteOriginIndexedVisitPhase_initial f t).trans hF0
  have hb : b₀ ≤ D := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (Nat.floor_le (mul_nonneg hDR.le u.2.1)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left u.2.2 hDR.le)
  obtain ⟨G,hCount,hGV,hG⟩ := finiteOpposite_complete_window_counted_turn_mass t.val s u w hPos hFold hCubic
  change 2*N*((u:ℝ)-(s:ℝ)) ≤ (G.card:ℝ)+16*H+2 at hCount
  by_cases hWin : a₀ < b₀
  · have hk : a₀+(k+1) = b₀ := by dsimp only [k]; omega
    let idx (i : Fin (k+1)) : Fin D := ⟨a₀+i.val, by have := i.isLt; omega⟩
    let B (i : Fin (k+1)) := (rows (idx i)).toCompanion
    let c (i : Fin (k+1)) := redArcPhysicalCenter (B i)
    let r (i : Fin (k+1)) := 1/|B i 1 0|
    let a (i : Fin (k+1)) := Real.arccos ((x ((idx i).val+1)-c i)/r i)
    let b (i : Fin (k+1)) := Real.arccos ((x (idx i).val-c i)/r i)
    have hStrip (i : Fin (k+1)) :=
      (rows (idx i)).strip hN (hx (Nat.lt_succ_self (idx i).val))
    have hEq (i : Fin (k+1)) : redArcAbscissas (c i) (r i) (a i) (b i) =
        Ioo (x (idx i).val) (x ((idx i).val+1)) := (hStrip i).2.2.2.2.1
    have hInto (i : Fin (k+1)) :
        redArcAbscissas (c i) (r i) (a i) (b i) ⊆
          Ico (0:ℝ) 1 ∩ Icc (finiteOriginIndexedContourAbscissa f t s)
            (finiteOriginIndexedContourAbscissa f t u) := by
      rw [hEq i]
      intro y hy
      have hi : (idx i).val+1 ≤ b₀ := by
        have hj := i.isLt
        change a₀+i.val+1 ≤ b₀
        omega
      have hLow : 0 ≤ x (idx i).val := hX0 ▸ hx.monotone (Nat.zero_le _)
      have hHigh : x ((idx i).val+1) ≤ 1 := hPeriod ▸ hx.monotone (hi.trans hb)
      refine ⟨⟨hLow.trans hy.1.le,hy.2.trans_le hHigh⟩,?_⟩
      simp only [finiteOriginIndexedContourAbscissa,hN,ite_true]
      exact complete_contour_visit_abscissas_subset D hD x hx s u (idx i).val
        (Nat.le_add_right _ _) hi hy
    have hDis : Pairwise (fun i j : Fin (k+1) =>
        Disjoint (redArcAbscissas (c i) (r i) (a i) (b i))
          (redArcAbscissas (c j) (r j) (a j) (b j))) := by
      have ht (i j : Fin (k+1)) (hij : i < j) :
          Disjoint (redArcAbscissas (c i) (r i) (a i) (b i))
            (redArcAbscissas (c j) (r j) (a j) (b j)) := by
        rw [hEq i,hEq j, Set.disjoint_left]
        intro y hi hj
        have hI : (idx i).val+1 ≤ (idx j).val := by
          change a₀+i.val+1 ≤ a₀+j.val
          have : i.val < j.val := hij
          omega
        exact (not_lt_of_ge (hx.monotone hI)) (hj.1.trans hi.2)
      intro i j hn
      rcases lt_or_gt_of_ne hn with hij|hji
      · exact ht i j hij
      · exact (ht j i hji).symm
    have hWeight (i : Fin k) : b i.succ-a i.castSucc = w (a₀+i.val) := by
      have hI : (a₀+i.val)+1 < D := by have hi := i.isLt; omega
      have hIdx0 : (idx i.castSucc).val = a₀+i.val := rfl
      have hIdx1 : (idx i.succ).val = a₀+i.val+1 := by
        change a₀+(i.val+1) = a₀+i.val+1
        omega
      have hIdx0' : idx i.castSucc = ⟨a₀+i.val,by omega⟩ := Fin.ext hIdx0
      have hIdx1' : idx i.succ = ⟨a₀+i.val+1,hI⟩ := Fin.ext hIdx1
      change _ = finiteOriginIndexedTurnWeight rows (a₀+i.val)
      rw [finiteOriginIndexedTurnWeight,dif_pos hI,FiniteOriginIndexedRedVisit.turn]
      rw [finiteOrigin_marked_arc_turn_eq_strip_angles]
      have hB0 := congrArg (fun j : Fin D => (rows j).toCompanion) hIdx0'
      have hB1 := congrArg (fun j : Fin D => (rows j).toCompanion) hIdx1'
      simpa only [a,b,c,r,B,hIdx0,hIdx1,hB0,hB1]
    have hFull (v : Vertex (.inl t.val)) (hv : v ∈ G) :
        Real.pi ≤ ∑ i ∈ Finset.univ.filter (fun i => vertex i = v), (b i.succ-a i.castSucc) := by
      simp_rw [hWeight]
      exact hG v hv
    have hMass := actual_fullAreaContourTimeKernel_of_counted_angular_window F t
      (finiteOriginIndexedContourAbscissa f) (finiteOriginIndexedContourAbscissa_strictMono f)
      (measurable_finiteOriginIndexedContourAbscissa hf) s u c r a b
      (fun i => (hStrip i).1) (fun i => (hStrip i).2.1)
      (fun i => (hStrip i).2.2.1) (fun i => (hStrip i).2.2.2.1)
      hInto hDis vertex G hGV (fun i => (hWeight i).symm ▸ hPos _) hFull (16*H+2)
      (by linarith only [hCount]) (fun i => (hStrip i).2.2.2.2.2)
    simpa only [show (1:ℝ)+(16*H+2) = 16*H+3 by ring] using hMass
  · have hk : k = 0 := by dsimp only [k]; omega
    have hNone : G = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨i,_,_⟩ := Finset.mem_image.mp (hGV hv)
      exact Fin.elim0 (Fin.cast hk i)
    rw [hNone,Finset.card_empty,Nat.cast_zero,zero_add] at hCount
    have hNonpos : (u:ℝ)-(s:ℝ)-(16*H+3)/(2*N) ≤ 0 := by
      have hv : (u:ℝ)-(s:ℝ) ≤ (16*H+3)/(2*N) := by
        apply (le_div_iff₀ (by positivity : 0 < 2*N)).mpr
        linarith only [hCount]
      exact sub_nonpos.mpr hv
    exact hNonpos.trans ENNReal.toReal_nonneg

end WP.V5.Brownian.BC
