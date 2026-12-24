import Papers.WP.Proof.Topology.RetainedPantsChart.CollarStretch
import Papers.WP.Proof.Topology.RetainedPantsChart.BoundaryComponents
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeCollarRetwist

/-! The three exact boundary circles of the standard pair of pants
support independent phase changes with any prescribed angular coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Function
open scoped unitInterval

namespace WP.Topology.RetainedPantsChart

open WP.Topology.StandardOrientable
open WP.Topology.CanonicalOrientableBoundary
open WP.Topology.CanonicalOrientableBoundary.UniformMatching
open LeanEval.Topology.ClassificationOfSurfaces WP.Topology.PlanarJordanBridge
open WP.Topology.SimpleLoopPrimitive

local instance : T2Space StockPants :=
  orientable_quotient_t2 0 3 (Or.inr (by decide))

/-- The actual angular source of each stock collar is the exact standard
free boundary component, including its closed fibre at zero. -/
def stockCollarBoundaryHomeomorph (j : Fin 3) : UnitCircle ≃ₜ freeCircleSet 0 3 j := by
  let f (z : UnitCircle) := collarCylinder j (z,0)
  have hCont : Continuous f := (continuous_collarCylinder j).comp (continuous_id.prodMk continuous_const)
  have hInj : Injective f := fun _ _ h => congrArg Prod.fst (collarCylinder_injective j h)
  exact (hCont.isClosedEmbedding hInj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (collarCylinder_at_zero j))

@[simp] theorem stockCollarBoundaryHomeomorph_val (j : Fin 3) (z : UnitCircle) :
    (stockCollarBoundaryHomeomorph j z).val = collarCylinder j (z,0) := rfl

private theorem stock_collar_point_mem_circle (j : Fin 3) (z : UnitCircle) :
    collarCylinder j (z,0) ∈ freeCircleSet 0 3 j :=
  (collarCylinder_at_zero j) ▸ mem_range_self z

private theorem stock_other_circle_avoids_collar {j k : Fin 3} (hjk : j ≠ k)
    {x : StockPants} (hx : x ∈ freeCircleSet 0 3 k) :
    x ∉ openCollar j 1 := by
  rintro ⟨z,d,_,rfl⟩
  have h0 : d = 0 := (collarCylinder_mem_freeSideSet_iff j z d).mp
    (mem_iUnion.mpr ⟨k,hx⟩)
  subst d
  exact Set.disjoint_left.mp (freeCircleSet_disjoint hjk) (stock_collar_point_mem_circle j z) hx

private def stockRadius : StockPants → ℝ :=
  Quot.lift (fun z : Complex.ClosedUnitDisc => ‖z.val‖)
    (fun _ _ h => stockQuotient_norm_eq 0 3 (Or.inr (by decide)) (Quot.sound h))

private theorem stockRadius_continuous : Continuous stockRadius :=
  continuous_quot_lift _ (continuous_norm.comp continuous_subtype_val)

/-- A common open disk around the original stock centre, away from
every collar involved in the three phase adjustments. -/
def stockCollarGerm : Set StockPants := {x | stockRadius x < 1/2}

theorem stockCollarGerm_open : IsOpen stockCollarGerm :=
  isOpen_lt stockRadius_continuous continuous_const

theorem stockCollarGerm_nonempty : stockCollarGerm.Nonempty := by
  let z : Complex.ClosedUnitDisc := ⟨0,by simp⟩
  refine ⟨Quot.mk _ z,?_⟩
  change ‖(0 : ℂ)‖ < 1/2
  norm_num

theorem stockCollarGerm_avoids_closed_collar (j : Fin 3) {x : StockPants}
    (hx : x ∈ stockCollarGerm) : x ∉ closedCollar j 1 := by
  rintro ⟨s,d,_,rfl⟩
  obtain ⟨t,ht,hst⟩ := circleParam_surjOn (mem_univ s)
  let a : unitInterval := ⟨t,ht⟩
  have he : circleParam a.val = s := hst
  rw [← he,collarCylinder_circleParam] at hx
  change ‖(diskPolar (collarAngle j a d) (collarRadius a d)).val‖ < 1/2 at hx
  rw [norm_diskPolar] at hx
  change 1 - d.val / 4 + freeIntervalDistance (collarLocalAngle a d) < 1/2 at hx
  have hNonneg : 0 ≤ freeIntervalDistance (collarLocalAngle a d) := le_max_left _ _
  linarith [d.property.2,hNonneg]

theorem stockCollarGerm_avoids_freeCircle (j : Fin 3) {x : StockPants}
    (hx : x ∈ stockCollarGerm) : x ∉ freeCircleSet 0 3 j := by
  intro h
  rw [← collarCylinder_at_zero] at h
  obtain ⟨z,rfl⟩ := h
  exact stockCollarGerm_avoids_closed_collar j hx ⟨z,0,by norm_num,rfl⟩

private theorem exists_one_stock_collar_retwist_isotopy (j : Fin 3) (L u : ℝ)
    (a : AddCircle L ≃ₜ UnitCircle) :
    ∃ G : unitInterval → StockPants ≃ₜ StockPants,
      Continuous (fun p : unitInterval × StockPants => G p.1 p.2) ∧
      (∀ p, G 0 p = p) ∧ (∀ t p, p ∈ stockCollarGerm → G t p = p) ∧
      (∀ t (k : Fin 3), k ≠ j → ∀ p ∈ freeCircleSet 0 3 k, G t p = p) ∧
      ∀ (t : unitInterval) (z : AddCircle L), G t (collarCylinder j (a z,0)) =
        collarCylinder j (a (z + ((t.val * u : ℝ) : AddCircle L)),0) := by
  let c := (Homeomorph.prodCongr a (Homeomorph.refl unitInterval)).trans (collarClosedCoordinates j)
  let W := (openCollar j 1)ᶜ
  have hClosed : IsClosed W := (isOpen_openCollar j 1 le_rfl).isClosed_compl
  have hCover : W ∪ (⋃ _ : Unit, closedCollar j 1) = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ openCollar j 1
    · exact Or.inr (mem_iUnion.mpr ⟨(),openCollar_subset_closedCollar j le_rfl hz⟩)
    · exact Or.inl hz
  have hOuter (p : closedCollar j 1) (hp : p.val ∈ W) : (c.symm p).2 = 1 := by
    let z := (c.symm p).1
    let d := (c.symm p).2
    have h : collarCylinder j (a z,d) = p.val :=
      congrArg Subtype.val (c.apply_symm_apply p)
    by_contra hd
    have hlt : d.val < 1 := lt_of_le_of_ne d.property.2 (fun h => hd (Subtype.ext h))
    exact hp ⟨a z,d,hlt,h⟩
  obtain ⟨G,hCont,hZero,hFix,hChange⟩ := WP.Topology.exists_relativeCollarRetwist_isotopy
    (ι := Unit) (fun _ => L) (fun _ => u) (fun _ => closedCollar j 1) W
    (fun _ => (closedCollar_compact j 1).isClosed) hClosed
    (fun a b hab => (hab (Subsingleton.elim a b)).elim) hCover (fun _ => c) (fun _ => hOuter)
  refine ⟨G,hCont,hZero,fun t p hp => hFix t p (fun ho => stockCollarGerm_avoids_closed_collar j hp
    (openCollar_subset_closedCollar j le_rfl ho)),
    fun t k hk p hp => hFix t p (stock_other_circle_avoids_collar hk.symm hp),fun t z => ?_⟩
  have he := hChange t () (z,0)
  rw [WP.Topology.relativeCollarRetwist_inner] at he
  exact he

/-- The three independent exact collar rotations form an isotopy of the
same stock pants, fixed on the common open interior disk. -/
theorem exists_stock_pants_collar_retwist_isotopy (L u : Fin 3 → ℝ)
    (a : ∀ j, AddCircle (L j) ≃ₜ UnitCircle) :
    ∃ G : unitInterval → StockPants ≃ₜ StockPants,
      Continuous (fun p : unitInterval × StockPants => G p.1 p.2) ∧
      (∀ p, G 0 p = p) ∧ (∀ t p, p ∈ stockCollarGerm → G t p = p) ∧
      ∀ (t : unitInterval) j (z : AddCircle (L j)),
        G t (collarCylinder j (a j z,0)) =
          collarCylinder j (a j (z + ((t.val * u j : ℝ) : AddCircle (L j))),0) := by
  classical
  choose G hCont hZero hCenter hFix hAngle using fun j => exists_one_stock_collar_retwist_isotopy j (L j) (u j) (a j)
  let H (t : unitInterval) := (G 0 t).trans ((G 1 t).trans (G 2 t))
  refine ⟨H,?_,?_,?_,?_⟩
  · exact (hCont 2).comp (continuous_fst.prodMk
      ((hCont 1).comp (continuous_fst.prodMk (hCont 0))))
  · intro p
    change G 2 0 (G 1 0 (G 0 0 p)) = p
    rw [hZero 0,hZero 1,hZero 2]
  · intro t p hp
    change G 2 t (G 1 t (G 0 t p)) = p
    rw [hCenter 0 t p hp,hCenter 1 t p hp,hCenter 2 t p hp]
  · intro t j
    fin_cases j
    · intro z
      change G 2 t (G 1 t (G 0 t (collarCylinder 0 (a 0 z,0)))) = _
      rw [hAngle 0 t,
        hFix 1 t 0 (by decide) _ (stock_collar_point_mem_circle 0 _),
        hFix 2 t 0 (by decide) _ (stock_collar_point_mem_circle 0 _)]
      rfl
    · intro z
      change G 2 t (G 1 t (G 0 t (collarCylinder 1 (a 1 z,0)))) = _
      rw [hFix 0 t 1 (by decide) _ (stock_collar_point_mem_circle 1 _),
        hAngle 1 t,hFix 2 t 1 (by decide) _ (stock_collar_point_mem_circle 1 _)]
      rfl
    · intro z
      change G 2 t (G 1 t (G 0 t (collarCylinder 2 (a 2 z,0)))) = _
      rw [hFix 0 t 2 (by decide) _ (stock_collar_point_mem_circle 2 _),
        hFix 1 t 2 (by decide) _ (stock_collar_point_mem_circle 2 _),hAngle 2 t]
      rfl

/-- Each stock cuff can be rotated in its own exact labelled arclength
parameter while keeping the common open interior disk fixed. -/
theorem exists_stock_pants_collar_retwists_relative (L u : Fin 3 → ℝ)
    (a : ∀ j, AddCircle (L j) ≃ₜ UnitCircle) :
    ∃ G : StockPants ≃ₜ StockPants, (∀ p ∈ stockCollarGerm, G p = p) ∧
      ∀ j (z : AddCircle (L j)), G (collarCylinder j (a j z,0)) =
        collarCylinder j (a j (z + (u j : AddCircle (L j))),0) := by
  obtain ⟨G,_,_,hFix,hAngle⟩ := exists_stock_pants_collar_retwist_isotopy L u a
  refine ⟨G 1,hFix 1,fun j z => ?_⟩
  have hOne : (1 : unitInterval).val = (1 : ℝ) := rfl
  simpa only [hOne,one_mul] using hAngle 1 j z

theorem exists_stock_pants_collar_retwists (L u : Fin 3 → ℝ)
    (a : ∀ j, AddCircle (L j) ≃ₜ UnitCircle) :
    ∃ G : StockPants ≃ₜ StockPants, ∀ j (z : AddCircle (L j)),
      G (collarCylinder j (a j z,0)) =
        collarCylinder j (a j (z + (u j : AddCircle (L j))),0) := by
  obtain ⟨G,_,h⟩ := exists_stock_pants_collar_retwists_relative L u a
  exact ⟨G,h⟩

#print axioms stockCollarBoundaryHomeomorph
#print axioms exists_stock_pants_collar_retwist_isotopy
#print axioms exists_stock_pants_collar_retwists_relative
#print axioms stockCollarGerm_open
#print axioms stockCollarGerm_nonempty
#print axioms stockCollarGerm_avoids_freeCircle

end WP.Topology.RetainedPantsChart
