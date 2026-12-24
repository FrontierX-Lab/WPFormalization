import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMeasuredKernelPeriodAction

/-! The physical period action distinguishes the genuine kernel markings,
even on a single fixed positive-length fibre. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Function
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.CutTree WP.V5.BoundaryRelabelProposal

variable {R : CofiniteSurfaceGroup} {g n r : ℕ} {P : PeripheralSystem R.val n}
  (D : ReferencePants R P g) (C : MeasurablePhysicalFNCoordinates D (fun _ => 0))
  (Z : BorderedWP.ZeroSliceIdentification P) (M : GeometricMarkingGroup P)
  (B : BorderedWP.InversePrecompositionAction P (fun _ => 0) M)
  (j : Fin r ↪ Fin (pantsDimension g n))

local notation "Γ" => R.val
local notation "a" => fun i => D.axis (j i)
local notation "sides" => fun i => D.sides (j i)
local notation "V" => Vertex Γ a
local notation "W" i:max => orderedLiftedWall Γ a i 1
local notation "T" => BorderedWP.MarkedRepresentation P (fun _ => 0)
local notation "p" => mappingClassOf P M
local notation "moved" f:max ρ:max =>
  (C.chart (BorderedWP.move P _ B (p f⁻¹) (BorderedWP.toMarkedClass ρ))).val

include Z in
private theorem original_inner_kernel_measured_action_of_directed_periods
    (l right : Fin r → V) (i₀ : Fin r)
    (hEdges : ∀ i, l i ≠ right i ∧
      (W i).val ⊆ frontier (componentRegion Γ a (l i)) ∧
      (W i).val ⊆ frontier (componentRegion Γ a (right i)) ∧
      original_singleton_cut_collapse Γ a i (l i) =
        actualSingleCutComponentEquiv Γ (D.axis (j i)) (D.sides (j i)).left ∧
      original_singleton_cut_collapse Γ a i (right i) =
        actualSingleCutComponentEquiv Γ (D.axis (j i)) (D.sides (j i)).right)
    (hNoncyc : ∀ v : V, ¬ IsCyclic (componentStabilizer Γ a v))
    (f : M.geometricAut) (q : V → Deck Γ)
    (hf : ∀ v (d : Deck Γ), d • v = v → f.val d = q v*d*(q v)⁻¹)
    (m : Fin r → ℤ) (hm : ∀ i, (q (l i))⁻¹*q (right i) = (D.axis (j i)).deck^(m i))
    (ρ : T) : moved f ρ =
      let x := (C.chart (BorderedWP.toMarkedClass ρ)).val
      (x.1,fun k => x.2 k + ∑ i : Fin r, if j i = k then (m i : ℝ)*x.1 (j i) else 0) := by
  have hS : IsSimpleCut Γ a := ⟨fun i => D.simple (j i),
    fun i k h => D.disjoint (j i) (j k) (j.injective.ne h)⟩
  have hWall (i : Fin r) : l i ≠ right i ∧
      (W i).val ⊆ frontier (componentRegion Γ a (l i)) ∧
      (W i).val ⊆ frontier (componentRegion Γ a (right i)) :=
    ⟨(hEdges i).1,(hEdges i).2.1,(hEdges i).2.2.1⟩
  obtain ⟨k,w,hw,hk,hMove⟩ :=
    exists_original_measured_physical_period_marking D C Z M B j l right hEdges m
  obtain ⟨b,hb⟩ := original_cut_kernel_conjugate_of_physical_weights Γ a hS hNoncyc l right hWall
    f.val k.val q w hf hw (fun i => (hm i).trans (hk i).symm) (l i₀)
  let I : M.geometricAut := ⟨MulAut.conj b,M.all_inner b⟩
  have hI : I ∈ M.inner := (M.inner_mem I).mpr ⟨b,rfl⟩
  let : M.inner.Normal := M.inner_normal
  have hOne : p I = 1 := (QuotientGroup.eq_one_iff _).mpr hI
  have hF : f = I*k := Subtype.ext (MulEquiv.ext hb)
  have hClass : p f = p k := by rw [hF,map_mul,hOne,one_mul]
  rw [show p f⁻¹ = p k⁻¹ by rw [map_inv,map_inv,hClass]]
  exact hMove ρ

include Z in
/-- Two original markings with trivial child action give the same original
mapping class if their measured shifts agree at one actual marked point. -/
theorem original_inner_kernel_classes_equal_of_same_measured_point
    (i₀ : Fin r) (hNoncyc : ∀ v : V, ¬ IsCyclic (componentStabilizer Γ a v))
    (f k : M.geometricAut)
    (hf : ∀ v : V, ∃ b : Deck Γ, ∀ d : Deck Γ, d • v = v → f.val d = b*d*b⁻¹)
    (hk : ∀ v : V, ∃ b : Deck Γ, ∀ d : Deck Γ, d • v = v → k.val d = b*d*b⁻¹)
    (ρ : T) (he : moved f ρ = moved k ρ) : p f = p k := by
  classical
  have hS : IsSimpleCut Γ a := ⟨fun i => D.simple (j i),
    fun i e h => D.disjoint (j i) (j e) (j.injective.ne h)⟩
  choose q hq using hf
  choose w hw using hk
  obtain ⟨l,right,hEdges⟩ := exists_original_physical_kernel_directed_edges Γ a hS sides
  have hWall (i : Fin r) : l i ≠ right i ∧
      (W i).val ⊆ frontier (componentRegion Γ a (l i)) ∧
      (W i).val ⊆ frontier (componentRegion Γ a (right i)) :=
    ⟨(hEdges i).1,(hEdges i).2.1,(hEdges i).2.2.1⟩
  obtain ⟨m,hm⟩ := exists_original_physical_cut_kernel_periods Γ a hS hNoncyc l right hWall f.val q hq
  obtain ⟨z,hz⟩ := exists_original_physical_cut_kernel_periods Γ a hS hNoncyc l right hWall k.val w hw
  have hCoord := (original_inner_kernel_measured_action_of_directed_periods D C Z M B j
    l right i₀ hEdges hNoncyc f q hq m hm ρ).symm.trans (he.trans
      (original_inner_kernel_measured_action_of_directed_periods D C Z M B j
        l right i₀ hEdges hNoncyc k w hw z hz ρ))
  let x := C.chart (BorderedWP.toMarkedClass ρ)
  have hSum (u : Fin r → ℤ) (i : Fin r) :
      (∑ d : Fin r, if j d = j i then (u d : ℝ)*x.val.1 (j d) else 0) =
        (u i : ℝ)* x.val.1 (j i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro d _ hd
      rw [ite_eq_right (j.injective.ne hd)]
    · simp
  have hPowers (i : Fin r) : m i = z i := by
    have hTw := congrArg (fun y : FNCoordinateSpace g n => y.2 (j i)) hCoord
    change x.val.2 (j i) + (∑ d : Fin r, if j d = j i then (m d : ℝ)*x.val.1 (j d) else 0) =
      x.val.2 (j i) + (∑ d : Fin r, if j d = j i then (z d : ℝ)*x.val.1 (j d) else 0) at hTw
    rw [hSum,hSum] at hTw
    exact_mod_cast (mul_right_cancel₀ (ne_of_gt (x.property (j i))) (add_left_cancel hTw))
  obtain ⟨b,hb⟩ := original_cut_kernel_conjugate_of_physical_weights Γ a hS hNoncyc l right hWall
    f.val k.val q w hq hw (fun i => by rw [hm i,hz i,hPowers i]) (l i₀)
  let I : M.geometricAut := ⟨MulAut.conj b,M.all_inner b⟩
  have hI : I ∈ M.inner := (M.inner_mem I).mpr ⟨b,rfl⟩
  let : M.inner.Normal := M.inner_normal
  have hOne : p I = 1 := (QuotientGroup.eq_one_iff _).mpr hI
  have hF : f = I*k := Subtype.ext (MulEquiv.ext hb)
  rw [hF,map_mul,hOne,one_mul]

end WP.V5.GenuineChildCut
