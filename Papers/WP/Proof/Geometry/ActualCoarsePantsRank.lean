import Papers.WP.Proof.Geometry.ActualOrderedCoarseGenus

/-! A coarse chamber containing two removed cuffs of a full original
pants decomposition has at least two pants of physical area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open WP.External PrimitiveAxisBridge GlobalFactory WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {n r k : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Function.Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
    (Ico 0 (Classes.length Δ (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
  (ι : Fin k ↪ Fin r)

local notation "F" => orderedCut Δ κ
local notation "E" => orderedCut Δ (κ ∘ ι)
local notation "hiC" => hi.comp ι.injective
local notation "hsC" => fun i : Fin k => hs (ι i)
local notation "hdC" => fun (i j : Fin k) h => hd (ι i) (ι j) (ι.injective.ne h)
local notation "C" => cutData Δ κ hi hs hd hf β
local notation "D" => cutData Δ (κ ∘ ι) hiC hsC hdC hf β
local notation "α" => componentEquiv Δ κ hi hs hd hf β
local notation "η" => componentEquiv Δ (κ ∘ ι) hiC hsC hdC hf β
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β ι

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
private theorem actual_coarse_pants_cut_subset : E ⊆ F := by
  classical
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨ι i,Finset.mem_univ _,rfl⟩

/-- An omitted original cuff belongs to the common coarse chamber of its
actual two fine incidences. The measured chamber is the original quotient. -/
theorem actual_removed_pants_cuff_in_coarse_chamber (i : Fin r) (hiOmit : i ∉ range ι) :
    Classes.trace Δ (κ i) ⊆
      componentImage Δ E ((η).symm (parent ((C).edgeVertex (i,0)))) := by
  classical
  intro x hx
  let hEF := actual_coarse_pants_cut_subset Δ κ ι
  have hxE : x ∈ complement Δ E := by
    rintro ⟨d,hdE,hxd⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hdE
    exact Set.disjoint_left.mp (hd i (ι j) (fun h => hiOmit ⟨j,h.symm⟩)) hx hxd
  have hFine := trace_subset_frontier_side_vertex Δ κ hi hs hd (i,0) hx
  have h := mem_coarse_chamber_of_closure Δ F E hEF _ (frontier_subset_closure hFine) hxE
  change x ∈ componentImage Δ E ((η).symm ((η)
    (nativeCoarsenVertex Δ F E hEF ((α).symm ((α) (sideVertex Δ κ hi hs hd (i,0)))))))
  simpa only [Equiv.symm_apply_apply] using h

private theorem actual_coarse_chamber_measured_pants_count
    (w : Fin (D).components)
    (hPants : ∀ v : Fin (C).components, (C).genus v = 0 ∧ (C).boundaryCount v = 3) :
    (OrbitSurface.area Δ).real (componentImage Δ E ((η).symm w)) =
      ((Finset.univ.filter (fun v : Fin (C).components => parent v = w)).card : ℝ) *
        (2 * Real.pi) := by
  classical
  let hEF := actual_coarse_pants_cut_subset Δ κ ι
  let V := Finset.univ.filter fun v : Fin (C).components => parent v = w
  let U := {v : Components Δ F // nativeCoarsenVertex Δ F E hEF v = (η).symm w}
  let : Finite (Components Δ F) := Finite.of_equiv (Fin (C).components) (α).symm
  let Q : U ≃ ↥V := (α).subtypeEquiv (by
    intro x
    change nativeCoarsenVertex Δ F E hEF x = (η).symm w ↔ (α) x ∈ V
    simp only [V,Finset.mem_filter,Finset.mem_univ,true_and,nativeOrderedParentLabel,
      Equiv.symm_apply_apply]
    exact (η).eq_symm_apply)
  have hArea : OrbitSurface.area Δ (componentImage Δ E ((η).symm w)) =
      ∑ v ∈ V, OrbitSurface.area Δ (componentImage Δ F ((α).symm v)) := calc
    _ = ∑' x : U, OrbitSurface.area Δ (componentImage Δ F x.val) :=
      native_coarse_chamber_area_eq_tsum Δ F E hEF _
    _ = ∑' v : ↥V, OrbitSurface.area Δ (componentImage Δ F ((α).symm v.val)) := by
      have h := Q.tsum_eq (fun v : ↥V => OrbitSurface.area Δ (componentImage Δ F ((α).symm v.val)))
      convert h using 1
      apply tsum_congr
      intro x
      rw [show (Q x).val = (α) x.val by rfl,Equiv.symm_apply_apply]
    _ = _ := by
      rw [tsum_fintype]
      exact Finset.sum_coe_sort V
        (fun v => OrbitSurface.area Δ (componentImage Δ F ((α).symm v)))
  have hReal := congrArg ENNReal.toReal hArea
  rw [ENNReal.toReal_sum
    (fun _ _ => ne_top_of_le_ne_top hf (measure_mono (subset_univ _)))] at hReal
  have hFine (v : Fin (C).components) :
      (OrbitSurface.area Δ).real (componentImage Δ F ((α).symm v)) = 2 * Real.pi := by
    rw [native_cut_component_area_real Δ κ hi hs hd hf β v,(hPants v).1,(hPants v).2]
    norm_num
  simp_rw [← Measure.real_def,hFine,Finset.sum_const,nsmul_eq_mul] at hReal
  exact hReal

open _root_.Classical in
/-- At least two removed cuffs in the same actual coarse chamber force
area at least `4π`, since each original fine pant has area `2π`. -/
theorem actual_coarse_chamber_area_large_of_two_removed_pants_cuffs
    (w : Fin (D).components)
    (hPants : ∀ v : Fin (C).components, (C).genus v = 0 ∧ (C).boundaryCount v = 3)
    (hTwo : 2 ≤ (Finset.univ.filter (fun i : Fin r =>
      i ∉ range ι ∧ parent ((C).edgeVertex (i,0)) = w)).card) :
    4 * Real.pi ≤ (OrbitSurface.area Δ).real (componentImage Δ E ((η).symm w)) := by
  classical
  let V := Finset.univ.filter fun v : Fin (C).components => parent v = w
  have hReal := actual_coarse_chamber_measured_pants_count Δ κ hi hs hd hf β ι w hPants
  rw [hReal]
  suffices 2 ≤ V.card by
    have h : (2 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast this
    nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * Real.pi by positivity)]
  by_contra! hSmall
  have hGen := native_ordered_coarse_chamber_genus Δ κ hi hs hd hf β ι w
  change (∑ v ∈ V, (C).genus v) + _ + 1 = V.card + (D).genus w at hGen
  simp_rw [(hPants _).1,Finset.sum_const_zero] at hGen
  have hG : 2 ≤ (D).genus w := by omega
  have hG' : (2 : ℝ) ≤ ((D).genus w : ℝ) := by exact_mod_cast hG
  have hV : (V.card : ℝ) ≤ 1 := by exact_mod_cast (show V.card ≤ 1 by omega)
  have hCoarse := native_cut_component_area_real Δ (κ ∘ ι) hiC hsC hdC hf β w
  rw [hReal] at hCoarse
  have hUnits := mul_left_cancel₀ (show (2 : ℝ) * Real.pi ≠ 0 by positivity)
    ((mul_comm (2 * Real.pi) (V.card : ℝ)).trans hCoarse)
  have hB : (0 : ℝ) ≤ ((D).boundaryCount w : ℝ) := by positivity
  linarith only [hUnits,hG',hV,hB]

open _root_.Classical in
/-- An actual coarse chamber containing an additional original cuff has
area greater than one pant or is a one-holed torus at that area. -/
theorem actual_coarse_chamber_large_or_torus_of_removed_pants_cuff
    (w : Fin (D).components)
    (hPants : ∀ v : Fin (C).components, (C).genus v = 0 ∧ (C).boundaryCount v = 3)
    (hOne : 0 < (Finset.univ.filter (fun i : Fin r =>
      i ∉ range ι ∧ parent ((C).edgeVertex (i,0)) = w)).card) :
    2 * Real.pi < (OrbitSurface.area Δ).real (componentImage Δ E ((η).symm w)) ∨
      (OrbitSurface.area Δ).real (componentImage Δ E ((η).symm w)) = 2 * Real.pi ∧
        (D).genus w = 1 := by
  classical
  let V := Finset.univ.filter fun v : Fin (C).components => parent v = w
  have hReal : (OrbitSurface.area Δ).real (componentImage Δ E ((η).symm w)) =
      (V.card : ℝ) * (2 * Real.pi) :=
    actual_coarse_chamber_measured_pants_count Δ κ hi hs hd hf β ι w hPants
  have hSurj := (nativeOrderedCutGluing Δ κ hi hs hd hf β ι).vertex_surjective
  obtain ⟨v,hv⟩ := hSurj w
  have hvV : v ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
  have hNon : 0 < V.card := Finset.card_pos.mpr ⟨v,hvV⟩
  by_cases hMany : 2 ≤ V.card
  · left
    rw [hReal]
    have hV : (2 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hMany
    nlinarith only [mul_le_mul_of_nonneg_right hV (show 0 ≤ 2 * Real.pi by positivity),Real.pi_pos]
  have hSingle : V.card = 1 := by omega
  right
  have hSmall : (OrbitSurface.area Δ).real (componentImage Δ E ((η).symm w)) = 2 * Real.pi := by
    simp only [hReal,hSingle,Nat.cast_one,one_mul]
  refine ⟨hSmall,?_⟩
  have hGen := native_ordered_coarse_chamber_genus Δ κ hi hs hd hf β ι w
  change (∑ v ∈ V, (C).genus v) + _ + 1 = V.card + (D).genus w at hGen
  simp_rw [(hPants _).1,Finset.sum_const_zero,hSingle] at hGen
  have hPos : 0 < (D).genus w := by omega
  have hCoarse := native_cut_component_area_real Δ (κ ∘ ι) hiC hsC hdC hf β w
  rw [hSmall] at hCoarse
  have hUnits := mul_left_cancel₀ (show (2 : ℝ) * Real.pi ≠ 0 by positivity)
    ((mul_one (2 * Real.pi)).trans hCoarse)
  have hB : (0 : ℝ) ≤ ((D).boundaryCount w : ℝ) := by positivity
  have hRealGen : ((D).genus w : ℝ) < 2 := by linarith only [hUnits,hB]
  have hNat : (D).genus w < 2 := by exact_mod_cast hRealGen
  omega

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
