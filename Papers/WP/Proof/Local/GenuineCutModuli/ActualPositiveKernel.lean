import Papers.WP.Proof.Local.GenuineCutModuli.ActualMarkedPositivePeriods
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalIntegralCuffShoreWords
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalPhysicalKernelDirectedPeriods
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalPhysicalKernelPeriodCompleteness

/-! Finite products of the exact original integer Dehn twists realize
the prescribed physical period vectors in the measured parent chart. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.CutTree
open WP.V5.BoundaryRelabelProposal

variable {R : CofiniteSurfaceGroup} {g n r : ℕ} {P : PeripheralSystem R.val n}
  (D : ReferencePants R P g)
  (C₀ : MeasurablePhysicalFNCoordinates D (fun _ => 0))
  {L : Fin n → ℝ} (C : MeasurablePhysicalFNCoordinates D L)
  (Z : BorderedWP.ZeroSliceIdentification P) (M : GeometricMarkingGroup P)
  (B₀ : BorderedWP.InversePrecompositionAction P (fun _ => 0) M)
  (B : BorderedWP.InversePrecompositionAction P L M)
  (j : Fin r ↪ Fin (pantsDimension g n))

local notation "Γ" => R.val
local notation "a" => fun i => D.axis (j i)
local notation "sides" => fun i => D.sides (j i)
local notation "V" => Vertex Γ a
local notation "W" i:max => orderedLiftedWall Γ a i 1
local notation "T" => BorderedWP.MarkedRepresentation P L
local notation "p" => mappingClassOf P M

set_option maxHeartbeats 1500000 in
-- Elaborating the simultaneous period identity expands the actual chamber actions.
include Z C₀ B₀ in
/-- The kernel contains one simultaneous original marking for any
finitely prescribed vector of physical period shifts. Its actual
based periods are read in the oriented original edge frames. -/
theorem exists_positive_measured_physical_period_marking
    (l right : Fin r → V)
    (hEdges : ∀ i, l i ≠ right i ∧
      (W i).val ⊆ frontier (componentRegion Γ a (l i)) ∧
      (W i).val ⊆ frontier (componentRegion Γ a (right i)) ∧
      original_singleton_cut_collapse Γ a i (l i) =
        actualSingleCutComponentEquiv Γ (D.axis (j i)) (D.sides (j i)).left ∧
      original_singleton_cut_collapse Γ a i (right i) =
        actualSingleCutComponentEquiv Γ (D.axis (j i)) (D.sides (j i)).right)
    (m : Fin r → ℤ) :
    ∃ (f : M.geometricAut) (q : V → Deck Γ),
      (∀ v (d : Deck Γ), d • v = v → f.val d = q v*d*(q v)⁻¹) ∧
      (∀ i, (q (l i))⁻¹*q (right i) = (D.axis (j i)).deck^(m i)) ∧
      ∀ ρ : T,
        (C.chart (BorderedWP.move P _ B (p f⁻¹) (BorderedWP.toMarkedClass ρ))).val =
          let x := (C.chart (BorderedWP.toMarkedClass ρ)).val
          (x.1,fun k => x.2 k + ∑ i : Fin r, if j i = k then (m i : ℝ)*x.1 (j i) else 0) := by
  classical
  let : MulAction (MappingClass P M) (BorderedWP.MarkedClass P L) := B.action
  have hS : IsSimpleCut Γ a :=
    ⟨fun i => D.simple (j i),fun i k h => D.disjoint (j i) (j k) (j.injective.ne h)⟩
  have hFix (k : Fin r) : (D.axis (j k)).deck • l k = l k := by
    have hh : (D.axis (j k)).deck ∈ wallStabilizer Γ a (W k) := by
      rw [wallStabilizer_eq_primitive_zpowers Γ a (W k) k 1 rfl]
      simpa only [one_mul,inv_one,mul_one] using Subgroup.mem_zpowers (D.axis (j k)).deck
    exact wallStabilizer_fixes_chamber Γ a hS (W k) _ hh (l k) (hEdges k).2.1
  have hFin (U : Finset (Fin r)) : ∃ (f : M.geometricAut) (q : V → Deck Γ),
      (∀ v (d : Deck Γ), d • v = v → f.val d = q v*d*(q v)⁻¹) ∧
      (∀ i, (q (l i))⁻¹*q (right i) =
        (D.axis (j i)).deck^(if i ∈ U then m i else 0)) ∧
      ∀ ρ : T,
        (C.chart (BorderedWP.move P _ B (p f⁻¹) (BorderedWP.toMarkedClass ρ))).val =
          let x := (C.chart (BorderedWP.toMarkedClass ρ)).val
          (x.1,fun k => x.2 k + ∑ i ∈ U, if j i = k then (m i : ℝ)*x.1 (j i) else 0) := by
    induction U using Finset.induction_on with
    | empty =>
      refine ⟨1,fun _ => 1,fun _ _ _ => by simp,fun _ => by simp,fun ρ => ?_⟩
      simp only [BorderedWP.move,inv_one,map_one,Finset.sum_empty,add_zero,Prod.mk.eta]
      exact congrArg (fun x => (C.chart x).val)
        (one_smul (MappingClass P M) (BorderedWP.toMarkedClass ρ))
    | @insert i U hi h =>
      obtain ⟨f,q,hf,hq,hMeasure⟩ := h
      obtain ⟨b,hb,_⟩ := exists_original_measured_integral_cuff_action C₀ Z M B₀ (j i) (m i)
      have hTwist := original_integral_cuff_words_move_on_bordered_slice C B (j i) (m i) b hb
      obtain ⟨v,hv,hPeriod⟩ :=
        exists_original_physical_singleton_periods Γ a hS sides l right hEdges
          i b.val (m i) hb.1 (nativeIntegralCuffWords_right (j i) (m i) b.val hb)
      have hProduct := original_cut_inner_frames_compose_periods Γ a f.val b.val q v hf hv
      refine ⟨f*b,fun w => f.val (v w)*q w,hProduct.1,fun k => ?_,fun ρ => ?_⟩
      · have h := hProduct.2 (l k) (right k) (D.axis (j k)).deck
          (if k ∈ U then m k else 0) (if k = i then m i else 0) (hFix k) (hq k) (hPeriod k)
        by_cases hki : k = i
        · subst k
          simpa only [ite_eq_right hi,ite_true,zero_add,Finset.mem_insert_self] using h
        · simpa only [ite_eq_right hki,add_zero,Finset.mem_insert,hki,false_or,ite_false] using h
      · have hMove : BorderedWP.move P _ B (p ((f*b)⁻¹)) (BorderedWP.toMarkedClass ρ) =
          BorderedWP.move P _ B (p b⁻¹)
            (BorderedWP.move P _ B (p f⁻¹) (BorderedWP.toMarkedClass ρ)) := by
          rw [mul_inv_rev,map_mul]
          exact mul_smul _ _ _
        obtain ⟨τ,hτ⟩ :=
          Quot.exists_rep (BorderedWP.move P _ B (p f⁻¹) (BorderedWP.toMarkedClass ρ))
        have hτ' : BorderedWP.toMarkedClass τ =
            BorderedWP.move P _ B (p f⁻¹) (BorderedWP.toMarkedClass ρ) := hτ
        have hCoord := hMeasure ρ
        rw [←hτ'] at hCoord
        rw [hMove,←hτ',hTwist τ,←C.actualLength τ (j i)]
        change ((C.chart (BorderedWP.toMarkedClass τ)).val.1,
          fun k => (C.chart (BorderedWP.toMarkedClass τ)).val.2 k +
            if k = j i then m i • (C.chart (BorderedWP.toMarkedClass τ)).val.1 (j i) else 0) = _
        rw [hCoord]
        apply Prod.ext
        · rfl
        · funext k
          dsimp only
          rw [Finset.sum_insert hi]
          by_cases hk : j i = k
          · simp only [hk,ite_true,zsmul_eq_mul]
            ring
          · simp only [ite_eq_right hk,ite_eq_right (Ne.symm hk),add_zero,zero_add]
  obtain ⟨f,q,hf,hq,hm⟩ := hFin Finset.univ
  refine ⟨f,q,hf,fun i => ?_,hm⟩
  simpa only [Finset.mem_univ,ite_true] using hq i

set_option maxHeartbeats 1500000 in
-- Elaborating the simultaneous period identity expands the actual chamber actions.
include Z C₀ B₀ in
/-- Every actual chamberwise-inner parent marking acts in the selected
measured chart by full integer periods of the original physical lengths. -/
theorem exists_positive_measured_inner_kernel_translation
    (i₀ : Fin r)
    (hNoncyc : ∀ v : V, ¬IsCyclic (componentStabilizer Γ a v))
    (f : M.geometricAut)
    (hInner : ∀ v : V, ∃ b : Deck Γ, ∀ d : Deck Γ, d • v = v → f.val d = b*d*b⁻¹) :
    ∃ m : Fin r → ℤ, ∀ ρ : T,
      (C.chart (BorderedWP.move P _ B (p f⁻¹) (BorderedWP.toMarkedClass ρ))).val =
        let x := (C.chart (BorderedWP.toMarkedClass ρ)).val
        (x.1,fun k => x.2 k + ∑ i : Fin r, if j i = k then (m i : ℝ)*x.1 (j i) else 0) := by
  classical
  have hS : IsSimpleCut Γ a :=
    ⟨fun i => D.simple (j i),fun i k h => D.disjoint (j i) (j k) (j.injective.ne h)⟩
  choose q hq using hInner
  obtain ⟨l,right,hEdge⟩ := exists_original_physical_kernel_directed_edges Γ a hS sides
  have hWall (i : Fin r) : l i ≠ right i ∧
      (W i).val ⊆ frontier (componentRegion Γ a (l i)) ∧
      (W i).val ⊆ frontier (componentRegion Γ a (right i)) :=
    ⟨(hEdge i).1,(hEdge i).2.1,(hEdge i).2.2.1⟩
  obtain ⟨m,hm⟩ :=
    exists_original_physical_cut_kernel_periods Γ a hS hNoncyc l right hWall f.val q hq
  obtain ⟨g,w,hw,hg,hMove⟩ :=
    exists_positive_measured_physical_period_marking D C₀ C Z M B₀ B j l right hEdge m
  obtain ⟨b,hb⟩ := original_cut_kernel_conjugate_of_physical_weights Γ a hS hNoncyc l right hWall
    f.val g.val q w hq hw (fun i => (hm i).trans (hg i).symm) (l i₀)
  let I : M.geometricAut := ⟨MulAut.conj b,M.all_inner b⟩
  have hI : I ∈ M.inner := (M.inner_mem I).mpr ⟨b,rfl⟩
  let : M.inner.Normal := M.inner_normal
  have hOne : p I = 1 := (QuotientGroup.eq_one_iff _).mpr hI
  have hF : f = I*g := Subtype.ext (MulEquiv.ext hb)
  have hClass : p f = p g := by rw [hF,map_mul,hOne,one_mul]
  have hInv : p f⁻¹ = p g⁻¹ := by rw [map_inv,map_inv,hClass]
  exact ⟨m,fun ρ => by rw [hInv]; exact hMove ρ⟩


end WP.V5.GenuineChildCut
