import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginUniqueSideMate
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginQuotientSideGluing
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginDeckNoEdgeReversal
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginLiftedFanRoutes
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalTriangleCorners
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginShapeDecoration

/-! The actual paired Klein sides give an oriented side involution on the
original finite quotient triangulation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.EuclideanConvexFan WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group

/-- A directed side has its original cyclic initial vertex index. -/
abbrev ActualOriginLiftedDirectedSide := ActualOriginLiftedFanCell S i × Fin 3

/-- A directed side of the same actual finite quotient triangle. -/
abbrev ActualOriginQuotientDirectedSide := ActualOriginQuotientFanCell S i × Fin 3

private theorem actual_origin_lifted_cyclic_side_geometry (t : ActualOriginLiftedFanCell S i)
    (k : Fin 3) :
    let v := actualOriginLiftedFanVertex S i t
    let a := v k
    let b := v (k+1)
    let c := v (k+2)
    (‖a‖ = 1 ∧ ‖b‖ = 1) ∧ 0 < orient a b c ∧
      actualOriginLiftedFanTriangle S i t = convexHull ℝ ({a,b,c} : Set ℂ) := by
  let v := actualOriginLiftedFanVertex S i t
  have hv := actual_origin_lifted_fan_vertex_geometry S i t
  have hT : actualOriginLiftedFanTriangle S i t = convexHull ℝ ({v 0,v 1,v 2} : Set ℂ) := rfl
  have h (a b c : ℂ) : ({a,b,c} : Set ℂ) = {b,c,a} := by
    ext x
    simp [or_comm,or_left_comm]
  fin_cases k
  · exact ⟨⟨hv.1 0,hv.1 1⟩,hv.2,hT⟩
  · exact ⟨⟨hv.1 1,hv.1 2⟩,(orient_cyclic (v 0) (v 1) (v 2)) ▸ hv.2,
      hT.trans (congrArg (convexHull ℝ) (h _ _ _))⟩
  · exact ⟨⟨hv.1 2,hv.1 0⟩,(orient_cyclic (v 2) (v 0) (v 1)).symm ▸ hv.2,
      hT.trans (congrArg (convexHull ℝ) ((h _ _ _).trans (h (v 1) (v 2) (v 0))))⟩

private theorem actual_origin_lifted_corners_injective (t : ActualOriginLiftedFanCell S i) :
    Function.Injective (actualOriginLiftedFanVertex S i t) := by
  let v := actualOriginLiftedFanVertex S i t
  have h := (actual_origin_lifted_fan_vertex_geometry S i t).2
  have h01 : v 0 ≠ v 1 := by
    intro he
    change 0 < orient (v 0) (v 1) (v 2) at h
    rw [he] at h
    simp [orient,cross] at h
  have h02 : v 0 ≠ v 2 := by
    intro he
    change 0 < orient (v 0) (v 1) (v 2) at h
    rw [←he,orient_self_left] at h
    exact lt_irrefl 0 h
  have h12 : v 1 ≠ v 2 := by
    intro he
    change 0 < orient (v 0) (v 1) (v 2) at h
    rw [←he,orient_self_right] at h
    exact lt_irrefl 0 h
  intro a b hab
  change v a = v b at hab
  fin_cases a <;> fin_cases b
  all_goals first
    | rfl
    | exact (h01 hab).elim
    | exact (h01 hab.symm).elim
    | exact (h02 hab).elim
    | exact (h02 hab.symm).elim
    | exact (h12 hab).elim
    | exact (h12 hab.symm).elim

/-- Exact orientation-reversing physical incidence of two true lifted sides. -/
def ActualOriginOppositeLiftedSides (s t : ActualOriginLiftedDirectedSide S i) : Prop :=
  let u := actualOriginLiftedFanVertex S i s.1
  let v := actualOriginLiftedFanVertex S i t.1
  v t.2 = u (s.2+1) ∧ v (t.2+1) = u s.2

private theorem actual_origin_opposite_lifted_sides_symm (s t : ActualOriginLiftedDirectedSide S i)
    (h : ActualOriginOppositeLiftedSides S i s t) : ActualOriginOppositeLiftedSides S i t s :=
  ⟨h.2.symm,h.1.symm⟩

/-- The actual opposite directed side is uniquely determined upstairs. -/
theorem actual_origin_lifted_directed_side_mate_exists_unique
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (s : ActualOriginLiftedDirectedSide S i) : ∃! t, ActualOriginOppositeLiftedSides S i s t := by
  let v := actualOriginLiftedFanVertex S i s.1
  let a := v s.2
  let b := v (s.2+1)
  let c := v (s.2+2)
  obtain ⟨⟨ha,hb⟩,hABC,hT⟩ := actual_origin_lifted_cyclic_side_geometry S i s.1 s.2
  obtain ⟨u,⟨d,hU,hBAD⟩,hUnique⟩ :=
    actual_origin_lifted_fan_side_paired_unique S i hf s.1 a b c ha hb hABC hT
  let w := actualOriginLiftedFanVertex S i u
  have hW : actualOriginLiftedFanTriangle S i u = convexHull ℝ ({w 0,w 1,w 2} : Set ℂ) := rfl
  have hR := actual_origin_equal_oriented_triangle_hulls_cyclic (w 0) (w 1) (w 2) b a d
    (actual_origin_lifted_fan_vertex_geometry S i u).2 hBAD (hW.symm.trans hU)
  have hJ : ∃ j : Fin 3, w j = b ∧ w (j+1) = a := by
    rcases hR with ⟨hB,hA,_⟩ | ⟨hB,hA,_⟩ | ⟨hB,hA,_⟩
    · exact ⟨0,hB.symm,hA.symm⟩
    · exact ⟨1,hB.symm,hA.symm⟩
    · exact ⟨2,hB.symm,hA.symm⟩
  obtain ⟨j,hB,hA⟩ := hJ
  refine ⟨(u,j),⟨hB,hA⟩,?_⟩
  rintro ⟨t,k⟩ hk
  let z := actualOriginLiftedFanVertex S i t
  have h₁ : z k = b := hk.1
  have h₂ : z (k+1) = a := hk.2
  obtain ⟨_,hPos,hClosed⟩ := actual_origin_lifted_cyclic_side_geometry S i t k
  change 0 < orient (z k) (z (k+1)) (z (k+2)) at hPos
  change actualOriginLiftedFanTriangle S i t = convexHull ℝ ({z k,z (k+1),z (k+2)} : Set ℂ) at hClosed
  rw [h₁,h₂] at hPos hClosed
  have ht := hUnique t ⟨z (k+2),hClosed,hPos⟩
  subst t
  exact Prod.ext rfl (actual_origin_lifted_corners_injective S i u (h₁.trans hB.symm))

/-- The canonical chosen actual opposite directed side in the original universal lift. -/
def actualOriginLiftedSideMate
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤) (s : ActualOriginLiftedDirectedSide S i) :
    ActualOriginLiftedDirectedSide S i :=
  (actual_origin_lifted_directed_side_mate_exists_unique S i hf s).exists.choose

/-- The chosen opposite lifted side has the literal reversed true endpoints. -/
theorem actual_origin_lifted_side_mate_spec
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (s : ActualOriginLiftedDirectedSide S i) :
    ActualOriginOppositeLiftedSides S i s (actualOriginLiftedSideMate S i hf s) :=
  (actual_origin_lifted_directed_side_mate_exists_unique S i hf s).exists.choose_spec

private def actual_origin_lifted_side_move (g : Γ) (s : ActualOriginLiftedDirectedSide S i) :
    ActualOriginLiftedDirectedSide S i := ((s.1.1,g*s.1.2),s.2)

private theorem actual_origin_lifted_side_move_vertex (g : Γ)
    (s : ActualOriginLiftedDirectedSide S i) (l : Fin 3) :
    actualOriginLiftedFanVertex S i (actual_origin_lifted_side_move S i g s).1 l =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ)))
        (actualOriginLiftedFanVertex S i s.1 l) := by
  rcases s with ⟨⟨t,h⟩,k⟩
  have hB : actualOriginQuotientFanVertex S i t l ∈ closedBall (0 : ℂ) 1 := by
    have hN := (actual_origin_lifted_fan_vertex_geometry S i (t,1)).1 l
    rw [actual_origin_lifted_fan_vertex_eq_deck,Subgroup.coe_one,map_one,
      kleinAction_one_closed] at hN
    · simpa only [mem_closedBall,dist_zero_right] using hN.le
    · unfold actualOriginQuotientFanVertex
      fin_cases l <;> apply kleinAction_maps_closedDisk
      · simpa using (finiteKleinIdeal_norm _).le
      · simpa using (finiteKleinIdeal_norm _).le
      · simp
  change actualOriginLiftedFanVertex S i (t,g*h) l = _
  rw [actual_origin_lifted_fan_vertex_eq_deck,actual_origin_lifted_fan_vertex_eq_deck,
    Subgroup.coe_mul,slKleinAction_mul_closed _ _ hB]

private theorem actual_origin_opposite_lifted_sides_move (g : Γ)
    (s t : ActualOriginLiftedDirectedSide S i) (h : ActualOriginOppositeLiftedSides S i s t) :
    ActualOriginOppositeLiftedSides S i (actual_origin_lifted_side_move S i g s)
      (actual_origin_lifted_side_move S i g t) := by
  dsimp only [ActualOriginOppositeLiftedSides]
  simp only [actual_origin_lifted_side_move_vertex]
  exact ⟨congrArg _ h.1,congrArg _ h.2⟩

/-- The exact opposite directed side downstairs is the projection of
the original lifted side mate, using its recorded physical deck translation. -/
def actualOriginQuotientSideMate
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤) (s : ActualOriginQuotientDirectedSide S i) :
    ActualOriginQuotientDirectedSide S i :=
  let t := actualOriginLiftedSideMate S i hf ((s.1,1),s.2)
  (t.1.1,t.2)

/-- The physical quotient side matching is exactly an involution. -/
theorem actual_origin_quotient_side_mate_involutive
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤) :
    Function.Involutive (actualOriginQuotientSideMate S i hf) := by
  intro s
  let x : ActualOriginLiftedDirectedSide S i := ((s.1,1),s.2)
  let y := actualOriginLiftedSideMate S i hf x
  let z := actualOriginLiftedSideMate S i hf ((y.1.1,1),y.2)
  have hy : ActualOriginOppositeLiftedSides S i x y := actual_origin_lifted_side_mate_spec S i hf x
  have hMove := actual_origin_opposite_lifted_sides_move S i y.1.2⁻¹ y x
    (actual_origin_opposite_lifted_sides_symm S i x y hy)
  change ActualOriginOppositeLiftedSides S i ((y.1.1,y.1.2⁻¹ * y.1.2),y.2)
    ((s.1,y.1.2⁻¹*1),s.2) at hMove
  rw [inv_mul_cancel,mul_one] at hMove
  have hE := (actual_origin_lifted_directed_side_mate_exists_unique S i hf ((y.1.1,1),y.2)).unique
    (actual_origin_lifted_side_mate_spec S i hf ((y.1.1,1),y.2)) hMove
  change (z.1.1,z.2) = s
  exact (congrArg (fun u : ActualOriginLiftedDirectedSide S i => (u.1.1,u.2)) hE).trans
    (Prod.eta s)

/-- The true quotient side mate is the projection of any actual oriented
pairing between arbitrary lifts of the same directed sides. -/
theorem actual_origin_quotient_side_mate_eq_of_opposite
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (s t : ActualOriginLiftedDirectedSide S i) (h : ActualOriginOppositeLiftedSides S i s t) :
    actualOriginQuotientSideMate S i hf (s.1.1,s.2) = (t.1.1,t.2) := by
  let g := s.1.2⁻¹
  let z := actual_origin_lifted_side_move S i g t
  have hp := actual_origin_opposite_lifted_sides_move S i g s t h
  change ActualOriginOppositeLiftedSides S i ((s.1.1,s.1.2⁻¹*s.1.2),s.2) z at hp
  rw [inv_mul_cancel] at hp
  have hE := (actual_origin_lifted_directed_side_mate_exists_unique S i hf ((s.1.1,1),s.2)).unique
    (actual_origin_lifted_side_mate_spec S i hf ((s.1.1,1),s.2)) hp
  have hProjection := congrArg (fun w : ActualOriginLiftedDirectedSide S i => (w.1.1,w.2)) hE
  exact hProjection

/-- The original untranslated lift has exactly the original quotient corners. -/
theorem actual_origin_lifted_base_vertex_eq (t : ActualOriginQuotientFanCell S i) (k : Fin 3) :
    actualOriginLiftedFanVertex S i (t,1) k = actualOriginQuotientFanVertex S i t k := by
  simp only [actualOriginLiftedFanVertex,actualOriginLiftedFanFrame,Subgroup.coe_one,one_mul,
    actualOriginQuotientFanVertex]

/-- No actual quotient side is mated to its own directed side. Freeness of
the original deck action excludes the resulting endpoint reversal. -/
theorem actual_origin_quotient_side_mate_ne_self
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (s : ActualOriginQuotientDirectedSide S i) : actualOriginQuotientSideMate S i hf s ≠ s := by
  rcases s with ⟨t,k⟩
  intro hSelf
  let _ := S.free
  let x : ActualOriginLiftedDirectedSide S i := ((t,1),k)
  have hOpp := actual_origin_lifted_side_mate_spec S i hf x
  change ((actualOriginLiftedSideMate S i hf x).1.1,(actualOriginLiftedSideMate S i hf x).2) = (t,k)
    at hSelf
  generalize he : actualOriginLiftedSideMate S i hf x = y at hSelf hOpp
  rcases y with ⟨⟨u,g⟩,l⟩
  have hEq : (u,l) = (t,k) := hSelf
  have hU := congrArg Prod.fst hEq
  have hL := congrArg Prod.snd hEq
  dsimp only at hU hL
  subst u
  subst l
  let v := actualOriginQuotientFanVertex S i t
  have hN (l : Fin 3) : ‖v l‖ = 1 := by
    change ‖actualOriginQuotientFanVertex S i t l‖ = 1
    rw [←actual_origin_lifted_base_vertex_eq S i t l]
    exact (actual_origin_lifted_fan_vertex_geometry S i (t,1)).1 l
  have hPos := (actual_origin_lifted_cyclic_side_geometry S i (t,1) k).2.1
  change 0 < orient (actualOriginLiftedFanVertex S i (t,1) k)
    (actualOriginLiftedFanVertex S i (t,1) (k+1)) (actualOriginLiftedFanVertex S i (t,1) (k+2)) at hPos
  simp only [actual_origin_lifted_base_vertex_eq] at hPos
  apply actual_origin_deck_cannot_swap_ideal_side Γ g (v k) (v (k+1)) (v (k+2))
    (hN k) (hN (k+1)) (hN (k+2)) hPos
  have hA : actualOriginLiftedFanVertex S i (t,g) k = actualOriginLiftedFanVertex S i (t,1) (k+1) :=
    hOpp.1
  have hB : actualOriginLiftedFanVertex S i (t,g) (k+1) = actualOriginLiftedFanVertex S i (t,1) k :=
    hOpp.2
  simp only [actual_origin_lifted_fan_vertex_eq_deck] at hA hB
  simp only [Subgroup.coe_one,map_one] at hA hB
  have hDia (l : Fin 3) : v l ∈ closedBall (0 : ℂ) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using (hN l).le
  rw [kleinAction_one_closed (hDia (k+1))] at hA
  rw [kleinAction_one_closed (hDia k)] at hB
  exact ⟨hA,hB⟩

private theorem actual_origin_lifted_side_indices
    (t : ActualOriginLiftedFanCell S i) (a b c : ℂ)
    (hABC : 0 < orient a b c)
    (hTri : actualOriginLiftedFanTriangle S i t = convexHull ℝ ({a,b,c} : Set ℂ)) :
    let v := actualOriginLiftedFanVertex S i t
    ∃ k : Fin 3, a = v k ∧ b = v (k+1) := by
  intro v
  have hHull : actualOriginLiftedFanTriangle S i t = convexHull ℝ ({v 0,v 1,v 2} : Set ℂ) := rfl
  have hOrder := actual_origin_equal_oriented_triangle_hulls_cyclic (v 0) (v 1) (v 2) a b c
    (actual_origin_lifted_fan_vertex_geometry S i t).2 hABC (hHull.symm.trans hTri)
  rcases hOrder with ⟨ha,hb,_⟩ | ⟨ha,hb,_⟩ | ⟨ha,hb,_⟩
  · exact ⟨0,ha,hb⟩
  · exact ⟨1,ha,hb⟩
  · exact ⟨2,ha,hb⟩

set_option maxHeartbeats 850000 in
-- The two dependent original triangle indices are inferred from their exact cyclic corners.
/-- Every original physical step projects to an actual matching pair
of directed sides of the finite original quotient. -/
theorem actual_origin_quotient_mate_covers_lifted_step
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (s t : ActualOriginLiftedFanCell S i) (h : ActualOriginLiftedFanStep S i s t) :
    ∃ k l : Fin 3, actualOriginQuotientSideMate S i hf (s.1,k) = (t.1,l) := by
  obtain ⟨_,a,b,c,d,hABC,hBAD,hS,hT,_⟩ := h
  obtain ⟨k,ha,hb⟩ := actual_origin_lifted_side_indices S i s a b c hABC hS
  obtain ⟨l,hb',ha'⟩ := actual_origin_lifted_side_indices S i t b a d hBAD hT
  have hOpp : ActualOriginOppositeLiftedSides S i (s,k) (t,l) :=
    ⟨hb'.symm.trans hb,ha'.symm.trans ha⟩
  exact ⟨k,l,actual_origin_quotient_side_mate_eq_of_opposite S i hf (s,k) (t,l) hOpp⟩

end WP.V5.Brownian.BC
