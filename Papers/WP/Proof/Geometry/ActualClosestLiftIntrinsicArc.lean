import Papers.WP.Proof.Geometry.ActualClosestLiftArc
import Papers.WP.Proof.Geometry.ActualFirstExteriorArcEndpoints.Return

/-! A nearest-lift contact arc is embedded on the whole closed interval
in the intrinsic cut piece, even if its boundary copies meet downstairs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial
open WP.V5.Stage1.FirstExteriorArc

variable (Γ : Subgroup SL(2, ℝ))
variable (F : Finset (Classes.Primitive Γ))

set_option maxHeartbeats 700000 in
-- Both closest-foot identities are applied to the same literal original boundary lift.
/-- A nearest endpoint identification carries the whole geodesic arc line
into itself, using closest feet on the same original geometric boundary lift. -/
theorem closest_contact_endpoint_transport_preserves_line
    (S : Set (Set ℍ)) (A B : Set ℍ) (hA : A ∈ S) (hB : B ∈ S) (hAB : A ≠ B)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (h₀ : a 0 ∈ A) (h₁ : a ℓ ∈ B)
    (hMin : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, ℓ ≤ dist x y)
    (P : SL(2, ℝ)) (u : ℝ) (hu : conjugateAxis P u = a 0)
    (hP : range (conjugateAxis P) ⊆ A) (δ : Γ) (hδ : δ • a 0 = a ℓ)
    (hMove : (fun x : ℍ => δ • x) '' A ∈ S) :
    ∀ t : ℝ, (δ : SL(2, ℝ)) • a t ∈ range a := by
  let T : Set ℍ := (fun x : ℍ => δ • x) '' A
  have hTB : T = B := by
    by_contra hne
    have hY : a ℓ ∈ T := ⟨a 0,h₀,hδ⟩
    have h := hMin T hMove B hB hne (a ℓ) hY (a ℓ) h₁
    rw [dist_self] at h
    exact hℓ.not_ge h
  have hLength : dist (a 0) (a ℓ) = ℓ := by
    rw [ha.dist_eq,Real.dist_eq,zero_sub,abs_neg,abs_of_pos hℓ]
  have hNormY : ‖((P⁻¹ • a ℓ : ℍ) : ℂ)‖ = Real.exp u := by
    apply closest_framed_axis_norm P u (a ℓ)
    intro t
    rw [hu,hLength]
    exact hMin A hA B hB hAB _ (hP (mem_range_self t)) _ h₁
  let w : ℍ := δ⁻¹ • a 0
  have hδw : δ • w = a 0 := smul_inv_smul δ (a 0)
  have hDistance : dist (a 0) w = ℓ := by
    calc
      _ = dist (δ • a 0) (δ • w) := ((isometry_smul ℍ (δ : SL(2, ℝ))).dist_eq _ _).symm
      _ = dist (a ℓ) (a 0) := by rw [hδ,hδw]
      _ = _ := by rw [dist_comm,hLength]
  have hNormW : ‖((P⁻¹ • w : ℍ) : ℂ)‖ = Real.exp u := by
    apply closest_framed_axis_norm P u w
    intro t
    rw [hu,hDistance]
    have htB : δ • conjugateAxis P t ∈ B :=
      hTB ▸ (mem_image_of_mem _ (hP (mem_range_self t)) : δ • conjugateAxis P t ∈ T)
    have h := hMin A hA B hB hAB (a 0) h₀ _ htB
    have he : dist (conjugateAxis P t) w = dist (a 0) (δ • conjugateAxis P t) := by
      calc
        _ = dist (δ • conjugateAxis P t) (δ • w) :=
          ((isometry_smul ℍ (δ : SL(2, ℝ))).dist_eq _ _).symm
        _ = _ := by rw [hδw,dist_comm]
    rwa [he]
  have hNormX : ‖((P⁻¹ • a 0 : ℍ) : ℂ)‖ = Real.exp u := by
    rw [← hu]
    simp only [conjugateAxis,inv_smul_smul]
    exact norm_axis u
  obtain ⟨Q,hQ⟩ := exists_norm_circle_frame (Real.exp u) (Real.exp_pos u)
  have hx := point_in_composed_circle P Q (Real.exp u) hQ (a 0) hNormX
  have hy := point_in_composed_circle P Q (Real.exp u) hQ (a ℓ) hNormY
  have hw := point_in_composed_circle P Q (Real.exp u) hQ w hNormW
  have hNe : a 0 ≠ a ℓ := fun h => hℓ.ne (ha.injective h)
  have hLine := isometric_line_eq_axis_of_two_points a ha (P*Q) (a 0) (a ℓ) hNe
    (mem_range_self 0) (mem_range_self ℓ) hx hy
  obtain ⟨v,hv⟩ := hLine.symm.subset hw
  have hv₀ : v ≠ 0 := by
    intro he
    rw [he] at hv
    have he' : a ℓ = a 0 := hδ.symm.trans ((congrArg (δ • ·) hv).trans hδw)
    exact hNe he'.symm
  apply smul_line_preserved_of_two_points a ha δ v hv₀
  · have he : (δ : SL(2, ℝ)) • a 0 = a ℓ := hδ
    rw [he]
    exact mem_range_self ℓ
  · have he : (δ : SL(2, ℝ)) • a v = a 0 := by rw [hv]; exact hδw
    rw [he]
    exact mem_range_self 0

variable [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]

set_option maxHeartbeats 800000 in
-- The contradiction is on the original open cut component, using its true geodesic convexity.
/-- The endpoints of a true closest contact arc are distinct in the
intrinsic quotient by the stabilizer of its actual cut component. -/
theorem closest_lift_arc_intrinsic_endpoint_projection_ne
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
        (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (A B : Set ℍ) (hA : A ∈ liftLines Γ F) (hB : B ∈ liftLines Γ F) (hAB : A ≠ B)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (h₀ : a 0 ∈ A) (h₁ : a ℓ ∈ B)
    (hMin : ∀ U ∈ liftLines Γ F, ∀ V ∈ liftLines Γ F, U ≠ V →
      ∀ x ∈ U, ∀ y ∈ V, ℓ ≤ dist x y) :
    let z := a (ℓ/2)
    OrbitSurface.projection (pieceGroup Γ F z) (a 0) ≠
      OrbitSurface.projection (pieceGroup Γ F z) (a ℓ) := by
  intro z he
  have hPiece := closest_lift_arc_has_original_piece Γ F hs hd A B hA hB hAB a ha ℓ hℓ h₀ h₁ hMin
  have hz : z ∈ cutOpen Γ F := hPiece.1
  obtain ⟨δ',hδ'⟩ := (OrbitSurface.projection_eq_iff (pieceGroup Γ F z) (a 0) (a ℓ)).mp he
  obtain ⟨δ,hδS,hδEq⟩ := Subgroup.mem_map.mp δ'.property
  change (δ : SL(2, ℝ)) = (δ' : SL(2, ℝ)) at hδEq
  have hδ : δ • a 0 = a ℓ := by
    change (δ : SL(2, ℝ)) • a 0 = _
    rw [hδEq]
    exact hδ'
  have hA' := hA
  obtain ⟨c,hc,d,hAd⟩ := hA'
  let P := liftFrame Γ c d
  have hRange : A = range (conjugateAxis P) := hAd.trans (axisLift_eq_normalized Γ c d)
  obtain ⟨u,hu⟩ := hRange.subset h₀
  have hMove : (fun x : ℍ => δ • x) '' A ∈ liftLines Γ F := by
    rw [hAd]
    refine ⟨c,?_,δ*d,?_⟩
    · exact hc
    · unfold axisLift
      rw [image_image]
      simp only [mul_smul]
  have hLine := closest_contact_endpoint_transport_preserves_line Γ (liftLines Γ F)
    A B hA hB hAB a ha ℓ hℓ h₀ h₁ hMin P u hu hRange.symm.subset δ hδ hMove
  obtain ⟨q,hq⟩ := shift_of_line_preserved Γ a ha δ hLine
  have hqℓ : q = ℓ := by
    have hEq := ha.injective ((hq 0).symm.trans hδ)
    simpa only [zero_add] using hEq
  let T := cutComponent Γ F z
  have hPos : a (ℓ/2) ∈ T := mem_cutComponent Γ F z hz
  have hPosNeg : δ • a (-(ℓ/2)) = a (ℓ/2) := by
    change (δ : SL(2, ℝ)) • a (-(ℓ/2)) = _
    rw [hq,hqℓ,show -(ℓ/2)+ℓ = ℓ/2 by ring]
  have hInv : (fun x : ℍ => δ⁻¹ • x) '' T = T := (pieceStabilizer Γ F z).inv_mem hδS
  have hx : a (-(ℓ/2)) ∈ T := by
    have hMem := mem_image_of_mem (fun x : ℍ => δ⁻¹ • x) hPos
    rw [hInv] at hMem
    rwa [← hPosNeg,inv_smul_smul] at hMem
  have hZero : a 0 ∈ T := cutComponent_geodesicallyConvex Γ F z a ha (-(ℓ/2)) (ℓ/2) hx hPos 0
    (by rw [uIcc_of_le (by linarith only [hℓ])]; exact ⟨by linarith,by linarith⟩)
  have hOut : a 0 ∈ cutOpen Γ F := cutComponent_subset Γ F z hZero
  have hIn : a 0 ∈ upstairsCut Γ F := by
    rw [upstairsCut_eq_union]
    exact mem_iUnion.mpr ⟨A,mem_iUnion.mpr ⟨hA,h₀⟩⟩
  exact hOut hIn

/-- The whole closest contact arc embeds in the quotient of its original cut piece. -/
theorem closest_lift_arc_intrinsic_projection_injective
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
        (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (A B : Set ℍ) (hA : A ∈ liftLines Γ F) (hB : B ∈ liftLines Γ F) (hAB : A ≠ B)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (h₀ : a 0 ∈ A) (h₁ : a ℓ ∈ B)
    (hMin : ∀ U ∈ liftLines Γ F, ∀ V ∈ liftLines Γ F, U ≠ V →
      ∀ x ∈ U, ∀ y ∈ V, ℓ ≤ dist x y) :
    let z := a (ℓ/2)
    InjOn (OrbitSurface.projection (pieceGroup Γ F z) ∘ a) (Icc 0 ℓ) := by
  intro z s hsc t htc hEq
  have hSame : (OrbitSurface.projection Γ ∘ a) s = (OrbitSurface.projection Γ ∘ a) t := by
    obtain ⟨δ',hδ'⟩ := (OrbitSurface.projection_eq_iff (pieceGroup Γ F z) (a s) (a t)).mp hEq
    obtain ⟨δ,_,hδEq⟩ := Subgroup.mem_map.mp δ'.property
    change (δ : SL(2, ℝ)) = (δ' : SL(2, ℝ)) at hδEq
    refine (OrbitSurface.projection_eq_iff Γ (a s) (a t)).mpr ⟨δ,?_⟩
    change (δ : SL(2, ℝ)) • a s = a t
    rw [hδEq]
    exact hδ'
  have hCut := closest_lift_arc_in_cutOpen Γ F A B hA hB hAB a ha ℓ h₀ h₁ hMin
  have hInj := closest_lift_arc_projected_interior_injective Γ F A B hA hB hAB a ha ℓ h₀ h₁ hMin
  have hDistinct :=
    closest_lift_arc_intrinsic_endpoint_projection_ne Γ F hs hd A B hA hB hAB a ha ℓ hℓ h₀ h₁ hMin
  have hEnd (u : ℝ) (hu : u ∈ Icc 0 ℓ) (ho : u ∉ Ioo 0 ℓ) : u = 0 ∨ u = ℓ := by
    by_contra h
    push Not at h
    exact ho ⟨lt_of_le_of_ne hu.1 h.1.symm,lt_of_le_of_ne hu.2 h.2⟩
  have hEndCut (u : ℝ) (hu : u ∈ Icc 0 ℓ) (ho : u ∉ Ioo 0 ℓ) : a u ∈ upstairsCut Γ F := by
    rw [upstairsCut_eq_union]
    rcases hEnd u hu ho with rfl | rfl
    · exact mem_iUnion.mpr ⟨A,mem_iUnion.mpr ⟨hA,h₀⟩⟩
    · exact mem_iUnion.mpr ⟨B,mem_iUnion.mpr ⟨hB,h₁⟩⟩
  have hCutSame : a s ∈ upstairsCut Γ F ↔ a t ∈ upstairsCut Γ F := by
    change (OrbitSurface.projection Γ ∘ a) s ∈ cutTrace Γ F ↔
      (OrbitSurface.projection Γ ∘ a) t ∈ cutTrace Γ F
    rw [hSame]
  by_cases hso : s ∈ Ioo 0 ℓ
  · have hto : t ∈ Ioo 0 ℓ := by
      by_contra ht'
      exact hCut s hso (hCutSame.mpr (hEndCut t htc ht'))
    exact hInj hso hto hSame
  · have hto : t ∉ Ioo 0 ℓ := fun ht' => hCut t ht' (hCutSame.mp (hEndCut s hsc hso))
    rcases hEnd s hsc hso with rfl | rfl <;> rcases hEnd t htc hto with rfl | rfl
    · rfl
    · exact (hDistinct hEq).elim
    · exact (hDistinct hEq.symm).elim
    · rfl

/-- The original attained first contact lies on a single actual cut piece
and supplies an embedded closed arc on its intrinsic quotient. -/
theorem exists_actual_multicurve_contact_intrinsic_arc
    (hF : F.Nonempty) (hNC : ¬ IsCyclic Γ)
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
        (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d)) :
    ∃ A ∈ liftLines Γ F, ∃ B ∈ liftLines Γ F, A ≠ B ∧
      ∃ (a : ℝ → ℍ) (ℓ : ℝ), 0 < ℓ ∧ Isometry a ∧ a 0 ∈ A ∧ a ℓ ∈ B ∧
        (∀ U ∈ liftLines Γ F, ∀ V ∈ liftLines Γ F, U ≠ V →
          ∀ x ∈ U, ∀ y ∈ V, ℓ ≤ dist x y) ∧
        let z := a (ℓ/2)
        z ∈ cutOpen Γ F ∧ (∀ t ∈ Ioo 0 ℓ, a t ∈ interior (pieceDomain Γ F z)) ∧
          A ⊆ frontier (pieceDomain Γ F z) ∧ B ⊆ frontier (pieceDomain Γ F z) ∧
          InjOn (OrbitSurface.projection (pieceGroup Γ F z) ∘ a) (Icc 0 ℓ) := by
  obtain ⟨A,hA,B,hB,hAB,a,ℓ,hℓ,ha,h₀,h₁,hMin,_,_⟩ :=
    exists_actual_multicurve_contact_arc Γ F hF hNC hs hd
  obtain ⟨hz,hArc,hFront₀,hFront₁⟩ :=
    closest_lift_arc_has_original_piece Γ F hs hd A B hA hB hAB a ha ℓ hℓ h₀ h₁ hMin
  exact ⟨A,hA,B,hB,hAB,a,ℓ,hℓ,ha,h₀,h₁,hMin,hz,hArc,hFront₀,hFront₁,
    closest_lift_arc_intrinsic_projection_injective Γ F hs hd A B hA hB hAB a ha ℓ hℓ h₀ h₁ hMin⟩

end WP.Geometry.HyperbolicModel.FiniteCut
