import Papers.WP.Proof.Geometry.ActualNativeTwoCutSideGenus
import Papers.WP.Proof.RandomGeometry.PrimitiveOneEdgeClassification

/-! A small planar vertex of the true singleton cut bounds the area of
one of any two distinct complement sides of that very same waist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open FiniteCut.GlobalFactory FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CarrierCut WP.RandomGeometry

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {n : ℕ} (c : Classes.Primitive Δ)
  (hs : InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)

abbrev singletonWaistCutData :=
  cutData Δ (fun _ : Fin 1 => c) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => hs) (fun i j h => (h (Subsingleton.elim i j)).elim) hf β

private theorem slotCount_eq_one_of_connected_two
    (D : WP.External.MulticurveCutData n 1) (hConn : D.ConnectedWithin Finset.univ)
    (hTwo : D.components = 2) (a : Fin D.components) :
    slotCount D a = 1 := by
  obtain ⟨v,hv⟩ := WP.Critical.CutGraphData.edgeVertex_surjective D (by norm_num) hConn a
  unfold slotCount
  rw [show Finset.univ.filter (fun q : Fin 1 × Fin 2 => D.edgeVertex q = a) = {v} by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => OneEdgeCut.edgeVertex_injective D hConn hTwo (h.trans hv.symm),
      fun h => h.symm ▸ hv⟩, Finset.card_singleton]

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
private theorem singletonWaistCut_complement (c : Classes.Primitive Δ) :
    complement Δ (orderedCut Δ (fun _ : Fin 1 => c)) = (Classes.trace Δ c)ᶜ := by
  unfold complement
  congr 1
  ext z
  simp [cutTrace, orderedCut]

private theorem componentImage_eq_componentIn (F : Finset (Classes.Primitive Δ))
    (q : complement Δ F) :
    componentImage Δ F (ConnectedComponents.mk q) =
      connectedComponentIn (complement Δ F) q.val := by
  ext z
  by_cases hz : z ∈ complement Δ F
  · rw [componentImage_iff Δ F _ ⟨z,hz⟩, ConnectedComponents.coe_eq_coe',
      connectedComponentIn_eq_image q.property]
    let Z : complement Δ F := ⟨z,hz⟩
    change _ ↔ Subtype.val Z ∈ Subtype.val '' connectedComponent q
    rw [Subtype.val_injective.mem_set_image]
  · exact iff_of_false (fun h => hz (ambient_image_subset Δ F _ h))
      (fun h => hz (connectedComponentIn_subset _ _ h))

/-- A true two-vertex singleton cut gives distinct components of the
original geodesic complement. -/
theorem singletonWaistCutData_two_has_distinct_sides
    (hTwo : (singletonWaistCutData Δ c hs hf β).components = 2) :
    ∃ x ∉ Classes.trace Δ c, ∃ y ∉ Classes.trace Δ c,
      y ∉ connectedComponentIn (Classes.trace Δ c)ᶜ x := by
  let κ : Fin 1 → Classes.Primitive Δ := fun _ => c
  let F := orderedCut Δ κ
  let D := singletonWaistCutData Δ c hs hf β
  change D.components = 2 at hTwo
  let e : Components Δ F ≃ Fin D.components :=
    componentEquiv Δ κ (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hs)
      (fun i j h => (h (Subsingleton.elim i j)).elim) hf β
  let a : Fin D.components := ⟨0,by omega⟩
  let b : Fin D.components := ⟨1,by omega⟩
  have hab : a ≠ b := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  let X := representative Δ F (e.symm a)
  let Y := representative Δ F (e.symm b)
  have hF : complement Δ F = (Classes.trace Δ c)ᶜ := singletonWaistCut_complement Δ c
  have hx : X.val ∈ (Classes.trace Δ c)ᶜ := by
    rw [← hF]
    exact X.property
  have hy : Y.val ∈ (Classes.trace Δ c)ᶜ := by
    rw [← hF]
    exact Y.property
  refine ⟨X.val,hx,Y.val,hy,?_⟩
  intro h
  have h' : Y.val ∈ connectedComponentIn (complement Δ F) X.val :=
    (congrArg (fun U => Y.val ∈ connectedComponentIn U X.val) hF).symm ▸ h
  have hEq := (componentImage_iff Δ F (ConnectedComponents.mk X) Y).mp
    ((componentImage_eq_componentIn Δ F X).symm ▸ h')
  rw [show ConnectedComponents.mk X = e.symm a from representative_spec Δ F _,
      show ConnectedComponents.mk Y = e.symm b from representative_spec Δ F _] at hEq
  exact hab (e.symm.injective hEq.symm)

/-- The two actual complement components exhaust the two cut vertices.
If a planar vertex has at most `K+1` cusps, one of these components has
physical area at most `2πK`, by exact Gauss--Bonnet on the original cut. -/
theorem small_planar_vertex_bounds_one_original_side
    (hConn : (singletonWaistCutData Δ c hs hf β).ConnectedWithin Finset.univ)
    (hTwo : (singletonWaistCutData Δ c hs hf β).components = 2)
    (a : Fin (singletonWaistCutData Δ c hs hf β).components)
    (hPlanar : (singletonWaistCutData Δ c hs hf β).genus a = 0)
    (K : ℕ) (hSmall : ((singletonWaistCutData Δ c hs hf β).cuspSet {a}).card ≤ K+1)
    (x y : OrbitSurface Δ) (hx : x ∉ Classes.trace Δ c) (hy : y ∉ Classes.trace Δ c)
    (hxy : y ∉ connectedComponentIn (Classes.trace Δ c)ᶜ x) :
    OrbitSurface.area Δ (connectedComponentIn (Classes.trace Δ c)ᶜ x) ≤
        ENNReal.ofReal (2 * Real.pi * (K : ℝ)) ∨
      OrbitSurface.area Δ (connectedComponentIn (Classes.trace Δ c)ᶜ y) ≤
        ENNReal.ofReal (2 * Real.pi * (K : ℝ)) := by
  let κ : Fin 1 → Classes.Primitive Δ := fun _ => c
  have hi : Function.Injective κ := fun _ _ _ => Subsingleton.elim _ _
  have hS (i : Fin 1) : InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
      (Ico 0 (Classes.length Δ (κ i))) := hs
  have hd (i j : Fin 1) (h : i ≠ j) : Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)) :=
    (h (Subsingleton.elim i j)).elim
  let F := orderedCut Δ κ
  let D := cutData Δ κ hi hS hd hf β
  let e : Components Δ F ≃ Fin D.components := componentEquiv Δ κ hi hS hd hf β
  change D.ConnectedWithin Finset.univ at hConn
  change D.components = 2 at hTwo
  change D.genus a = 0 at hPlanar
  change (D.cuspSet {a}).card ≤ K+1 at hSmall
  let v := e.symm a
  have hF : complement Δ F = (Classes.trace Δ c)ᶜ := singletonWaistCut_complement Δ c
  let X : complement Δ F := ⟨x,hF.symm ▸ hx⟩
  let Y : complement Δ F := ⟨y,hF.symm ▸ hy⟩
  have hDistinct : ConnectedComponents.mk X ≠ ConnectedComponents.mk Y := by
    intro h
    apply hxy
    rw [← hF]
    have hm : y ∈ componentImage Δ F (ConnectedComponents.mk X) :=
      (componentImage_iff Δ F _ Y).mpr h.symm
    rwa [componentImage_eq_componentIn Δ F X] at hm
  have hCases : a = e (ConnectedComponents.mk X) ∨ a = e (ConnectedComponents.mk Y) := by
    by_contra h
    push Not at h
    have hp : Finset.card ({a,e (ConnectedComponents.mk X),e (ConnectedComponents.mk Y)} :
        Finset (Fin D.components)) = 3 := by
      simp [h.1,h.2,e.injective.ne hDistinct]
    have hu := Finset.card_le_univ ({a,e (ConnectedComponents.mk X),e (ConnectedComponents.mk Y)} :
      Finset (Fin D.components))
    simp only [Fintype.card_fin, hp, hTwo] at hu
    omega
  have hBound : OrbitSurface.area Δ (componentImage Δ F v) ≤
      ENNReal.ofReal (2 * Real.pi * (K : ℝ)) := by
    have hFin : OrbitSurface.area Δ (componentImage Δ F v) ≠ ⊤ :=
      ne_top_of_le_ne_top hf (measure_mono (subset_univ _))
    apply (ENNReal.le_ofReal_iff_toReal_le hFin (by positivity)).mpr
    have hArea := native_cut_component_area_real Δ κ hi hS hd hf β a
    change (OrbitSurface.area Δ (componentImage Δ F v)).toReal = _ at hArea
    have hCusps : cuspCount D a = (D.cuspSet {a}).card := by
      symm
      simpa only [Finset.sum_singleton] using selected_cusps_eq_sum D {a}
    rw [hArea,hPlanar,boundaryCount_eq D,slotCount_eq_one_of_connected_two D hConn hTwo a,hCusps]
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h : ((D.cuspSet {a}).card : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hSmall
    linarith only [h]
  rcases hCases with h | h
  · left
    rw [show v = ConnectedComponents.mk X from (congrArg e.symm h).trans (e.symm_apply_apply _),
      componentImage_eq_componentIn Δ F X] at hBound
    change OrbitSurface.area Δ (connectedComponentIn (complement Δ F) x) ≤ _ at hBound
    rwa [hF] at hBound
  · right
    rw [show v = ConnectedComponents.mk Y from (congrArg e.symm h).trans (e.symm_apply_apply _),
      componentImage_eq_componentIn Δ F Y] at hBound
    change OrbitSurface.area Δ (connectedComponentIn (complement Δ F) y) ≤ _ at hBound
    rwa [hF] at hBound

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
