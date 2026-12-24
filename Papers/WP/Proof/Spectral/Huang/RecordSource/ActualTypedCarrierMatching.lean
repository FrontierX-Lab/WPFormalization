import Papers.WP.Proof.Spectral.Huang.RecordSource.ActualTypedCarrierDescriptor
import Papers.WP.Proof.Local.ActualOrbitalClassAssignment.Assignments
import Papers.WP.Proof.Local.SourceRootTypes.SlotRange
import Papers.WP.Proof.Local.SourceRootCuspClasses.Flat

/-! Exact fixed-type slot quotient and full genus/cusp allocations for
proper physical carriers, with no large ambient genus hypothesis. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
namespace WP.V5.Spectral.TypedCarrier

open WP.External WP.Critical WP.V5.Local WP.V5.Local.CutSlot WP.V5.ActualSlots
open WP.V5.SlotQuotient WP.V5.SlotMatching WP.V5.RootType WP.V5.SourceSlotRealization
open WP.V5.SourceLabels WP.V5.RootCuspClass WP.V5.GlobalAllocation WP.V5.GlobalEdges
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.OrbitalVolume WP.V5.OrbitalClass WP.V5.CutEdgeReindex
open WP.External.HyperbolicPacking
open scoped BigOperators

open scoped _root_.Classical in
private theorem physical_has_exterior_of_components {n r : ℕ} (D : MulticurveCutData n r)
    (c : Fin D.components) (hc : 1 < D.components) (hConnected : D.ConnectedWithin Finset.univ)
    (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e, b) = c) : HasExterior D c := by
  have hc₀ : 0 < D.components := by omega
  let d₀ : Fin D.components := ⟨0, hc₀⟩
  let d₁ : Fin D.components := ⟨1, hc⟩
  have hne : d₀ ≠ d₁ := by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  obtain ⟨d, hd⟩ : ∃ d : Fin D.components, d ≠ c := by
    by_cases eq : d₀ = c
    · exact ⟨d₁, fun h => hne (eq.trans h.symm)⟩
    · exact ⟨d₀, eq⟩
  obtain ⟨i, hi⟩ := outside_slot_exists D c (canonicalLab D c) hStar hConnected d hd
  exact exterior_of_lab D c (canonicalLab D c) ⟨i, fun h => hd (hi.symm.trans h)⟩

open scoped _root_.Classical in
private theorem matching_components_gt_one {n r k : ℕ} (D : MulticurveCutData n r)
    (c : Fin D.components) (p : SlotPattern k) (m : NominalMatching D c p) :
    1 < D.components := by
  obtain ⟨b, hb⟩ := p.hasExterior
  let A : Block p := ⟨b,hb⟩
  let I := m.2.2.2.val
  let d := I.vertexEquiv.symm (outer p A)
  have hne : d ≠ c := by
    intro he
    apply outer_ne_root p A
    calc
      outer p A = I.vertexEquiv d := (I.vertexEquiv.apply_symm_apply _).symm
      _ = I.vertexEquiv c := congrArg I.vertexEquiv he
      _ = root p := m.2.2.2.property
  by_contra h
  apply hne
  apply Fin.ext
  have hd := d.isLt
  have hc := c.isLt
  omega

set_option maxHeartbeats 0 in
-- The matching uses the exact labelled slot data of the selected component.
open scoped _root_.Classical in
private theorem typed_component_matching_value {n r : ℕ} (D : MulticurveCutData n r)
    (c : Fin D.components) (g : ℕ)
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ v, D.genus v) + r + 1 = g + D.components)
    (st : ∀ v, WP.Stable (D.genus v) (D.boundaryCount v)) (h a k : ℕ) (w : ℝ) :
    (if (∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e, b) = c) ∧ carrierTypeMatch D c h a k
      then w else 0) =
    (k.factorial : ℝ)⁻¹ *
      (if D.genus c = h ∧ cuspCount D c = a then patternRootValue D c g hEuler st k w else 0) := by
  have hd : WP.Critical.CutGraphData.degree D c = slotCount D c := rfl
  have haD : WP.Critical.CutGraphData.cuspCount D c = cuspCount D c :=
    (cuspCount_eq D c).symm
  by_cases hT : D.genus c = h ∧ cuspCount D c = a
  · rw [ite_eq_left hT]
    by_cases hs : (∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e, b) = c) ∧ carrierTypeMatch D c h a k
    · rw [ite_eq_left hs]
      have hRank : k = slotCount D c := hs.2.2.2.2.symm.trans hd
      have he := physical_has_exterior_of_components D c hs.2.1 hConnected hs.1
      rw [hRank, complete_slot_value D c g hEuler st hConnected hs.1 he]
    · rw [ite_eq_right hs]
      have hz : patternRootValue D c g hEuler st k w = 0 := by
        unfold patternRootValue
        apply Finset.sum_eq_zero
        intro p _
        apply Finset.sum_eq_zero
        intro m _
        exact (hs ⟨matching_actual_star D c p m,
          matching_components_gt_one D c p m, hT.1, haD.trans hT.2,
          hd.trans (matching_slot_count D c p m).symm⟩).elim
      rw [hz, mul_zero]
  · rw [ite_eq_right hT, mul_zero]
    apply ite_eq_right
    intro hs
    exact hT ⟨hs.2.2.1, haD.symm.trans hs.2.2.2.1⟩

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  (Slices : ClassicalBorderedSlices W₀) (M : HuangBorderedModuliFamily.{u, v, w} G)
  (N : NativeBorderedFamilySource Slices M)
  (Top : MulticurveTopology.{u, v, w, z} G H) {n r k : ℕ}

set_option maxHeartbeats 0 in
-- The dependent matching and gluing products are compared on the same carrier.
open scoped _root_.Classical in
include N in
/-- For a fixed original normalized type, the physical cut expansion
has exactly the source slot factorial and includes all actual labelled
exterior allocations independently of the ambient complexity. -/
theorem actual_typed_carrier_class_sum (g h a : ℕ) (hk : 1 ≤ k) (x : PositiveLengths r)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    (∑ o : Top.Orbit g n r, (Top.coefficient o).toReal *
      ∑ c ∈ Finset.univ.filter (fun c =>
        (∀ e : Fin r, ∃ b : Fin 2, (Top.cut o).edgeVertex (e, b) = c) ∧
          carrierTypeMatch (Top.cut o) c h a k),
        (Top.cut o).volumeProduct G x.val * rootAverage M (Top.cut o) (Top.cut_stable o) c x f T) =
    (k.factorial : ℝ)⁻¹ *
      ∑ p : SlotPattern k, ∑ z : RootCuspAssignments p g h a (n := n),
        ∑ e : Fin r ≃ Fin (Fintype.card p.Edge),
          (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e).volumeProduct G x.val *
            rootAverage M (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
              (allocated_descriptor_stable p g h z.val e) (root p) x f T := by
  let weight (o : Top.Orbit g n r) (c : Fin (Top.cut o).components) :=
    (Top.cut o).volumeProduct G x.val * rootAverage M (Top.cut o) (Top.cut_stable o) c x f T
  let I (o : Top.Orbit g n r) (p : SlotPattern k) : Fintype (TypedMatching (Top.cut o) p h a) :=
    typedMatchingFintype (Top.cut o) p g h a (Top.cut_euler o) (Top.cut_stable o)
  let A (o : Top.Orbit g n r) (c : Fin (Top.cut o).components) (p : SlotPattern k) :
      Fintype (NominalMatching (Top.cut o) c p) :=
    allocationNominalMatchingFintype (Top.cut o) c p g (Top.cut_euler o) (Top.cut_stable o)
  have hs (o : Top.Orbit g n r) :
      (∑ c ∈ Finset.univ.filter (fun c =>
        (∀ e : Fin r, ∃ b : Fin 2, (Top.cut o).edgeVertex (e, b) = c) ∧
          carrierTypeMatch (Top.cut o) c h a k), weight o c) =
      (k.factorial : ℝ)⁻¹ * ∑ p : SlotPattern k,
        ∑ m : TypedMatching (Top.cut o) p h a, weight o m.1 := by
    rw [Finset.sum_filter]
    simp_rw [typed_component_matching_value (Top.cut o) _ g (Top.cut_connected o)
      (Top.cut_euler o) (Top.cut_stable o) h a k, ← Finset.mul_sum]
    congr 1
    unfold patternRootValue
    dsimp only
    let pred (c : Fin (Top.cut o).components) :=
      (Top.cut o).genus c = h ∧ cuspCount (Top.cut o) c = a
    let terms (c : Fin (Top.cut o).components) (p : SlotPattern k) :=
      ∑ _ : NominalMatching (Top.cut o) c p, weight o c
    have hSwap (c : Fin (Top.cut o).components) :
        (if pred c then ∑ p : SlotPattern k, terms c p else 0) =
        ∑ p : SlotPattern k, if pred c then terms c p else 0 := by
      by_cases hp : pred c <;> simp [hp]
    change (∑ c : Fin (Top.cut o).components,
      if pred c then ∑ p : SlotPattern k, terms c p else 0) = _
    simp_rw [hSwap]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    exact flat_root_type_matching_sum (Top.cut o) p g h a (Top.cut_euler o)
      (Top.cut_stable o) (weight o)
  change (∑ o : Top.Orbit g n r, (Top.coefficient o).toReal * ∑ c ∈ _, weight o c) = _
  simp_rw [hs]
  let V (p : SlotPattern k) (o : Top.Orbit g n r) :=
    ∑ m : TypedMatching (Top.cut o) p h a, weight o m.1
  have hFact : (∑ o : Top.Orbit g n r, (Top.coefficient o).toReal *
      ((k.factorial : ℝ)⁻¹ * ∑ p : SlotPattern k, V p o)) =
      (k.factorial : ℝ)⁻¹ * ∑ p : SlotPattern k,
        ∑ o : Top.Orbit g n r, (Top.coefficient o).toReal * V p o := by
    calc
      _ = ∑ o : Top.Orbit g n r, (k.factorial : ℝ)⁻¹ *
          ((Top.coefficient o).toReal * ∑ p : SlotPattern k, V p o) := by
        apply Finset.sum_congr rfl
        intro o _
        rw [mul_left_comm]
      _ = (k.factorial : ℝ)⁻¹ *
          ∑ o : Top.Orbit g n r, (Top.coefficient o).toReal * ∑ p : SlotPattern k, V p o :=
        (Finset.mul_sum _ _ _).symm
      _ = _ := by
        congr 1
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
  rw [hFact]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  exact actual_typed_orbital_class_sum W₀ Slices M N Top p g h a hk x f T B hf

end WP.V5.Spectral.TypedCarrier
