import Papers.WP.Proof.Geometry.ActualMulticurveFirstContact
import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Surgery
import Papers.WP.Proof.Geometry.ActualFiniteCutFullBoundary

/-! A geodesic joining a closest pair of actual multicurve lifts lies
inside an original cut piece and is embedded on its open interval. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial
open WP.V5.Stage1.FirstExteriorArc

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
variable (F : Finset (Classes.Primitive Γ))

omit [IsCancelSMul Γ ℍ] in
private theorem translated_liftLine_mem (δ : Γ) (V : Set ℍ) (hV : V ∈ liftLines Γ F) :
    (fun x : ℍ => δ • x) '' V ∈ liftLines Γ F := by
  obtain ⟨c,hc,g,rfl⟩ := hV
  refine ⟨c,hc,δ*g,?_⟩
  unfold axisLift
  rw [image_image]
  simp only [mul_smul]

omit [IsCancelSMul Γ ℍ] in
/-- The open actual shortest segment avoids every lift of the original
cut, even when the ends are two lifts of the same primitive class. -/
theorem closest_lift_arc_in_cutOpen
    (A B : Set ℍ) (hA : A ∈ liftLines Γ F) (hB : B ∈ liftLines Γ F) (hAB : A ≠ B)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (h₀ : a 0 ∈ A) (h₁ : a ℓ ∈ B)
    (hMin : ∀ U ∈ liftLines Γ F, ∀ V ∈ liftLines Γ F, U ≠ V →
      ∀ x ∈ U, ∀ y ∈ V, ℓ ≤ dist x y) :
    ∀ t ∈ Ioo 0 ℓ, a t ∈ cutOpen Γ F := by
  intro t ht
  change a t ∉ upstairsCut Γ F
  rw [upstairsCut_eq_union]
  intro he
  obtain ⟨V,hV⟩ := mem_iUnion.mp he
  obtain ⟨hVF,hx⟩ := mem_iUnion.mp hV
  by_cases hAV : A = V
  · have h := hMin V hVF B hB (hAV ▸ hAB) (a t) hx (a ℓ) h₁
    rw [ha.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)] at h
    linarith only [h,ht.1]
  · have h := hMin A hA V hVF hAV (a 0) h₀ (a t) hx
    rw [ha.dist_eq,dist_comm,Real.dist_eq,sub_zero,abs_of_pos ht.1] at h
    exact (not_le_of_gt ht.2) h

set_option maxHeartbeats 700000 in
-- Moving an actual boundary line and comparing two shortest pairs establishes line rigidity.
/-- An original nearest contact arc is embedded in its open interval. The
line family may be restricted as long as the acting deck group preserves it. -/
theorem closest_contact_arc_projected_interior_injective
    (S : Set (Set ℍ)) (A B : Set ℍ) (hA : A ∈ S) (hB : B ∈ S) (hAB : A ≠ B)
    (hMove : ∀ δ : Γ, (fun x : ℍ => δ • x) '' A ∈ S)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (h₀ : a 0 ∈ A) (h₁ : a ℓ ∈ B)
    (hAway : ∀ t ∈ Ioo 0 ℓ, a t ∉ B)
    (hMin : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, ℓ ≤ dist x y) :
    InjOn (OrbitSurface.projection Γ ∘ a) (Ioo 0 ℓ) := by
  have hNoRepeat (s t : ℝ) (hs : s ∈ Ioo 0 ℓ) (ht : t ∈ Ioo 0 ℓ) (hst : s < t)
      (he : OrbitSurface.projection Γ (a s) = OrbitSurface.projection Γ (a t)) : False := by
    obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Γ (a s) (a t)).mp he
    let T : Set ℍ := (fun x : ℍ => δ • x) '' A
    have hT : T ∈ S := hMove δ
    have hx : δ • a 0 ∈ T := mem_image_of_mem _ h₀
    have hLeft : dist (δ • a 0) (a t) = s := by
      calc
        _ = dist (δ • a 0) (δ • a s) := by rw [hδ]
        _ = dist (a 0) (a s) := (isometry_smul ℍ (δ : SL(2, ℝ))).dist_eq _ _
        _ = _ := by rw [ha.dist_eq,Real.dist_eq,zero_sub,abs_neg,abs_of_pos hs.1]
    have hRight : dist (a t) (a ℓ) = ℓ - t := by
      rw [ha.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
      ring
    have hTB : T = B := by
      by_contra hNe
      have h := hMin T hT B hB hNe (δ • a 0) hx (a ℓ) h₁
      have hD := dist_triangle (δ • a 0) (a t) (a ℓ)
      linarith only [h,hD,hLeft,hRight,hst]
    have hxB : δ • a 0 ∈ B := hTB ▸ hx
    obtain ⟨u,hu,huδ⟩ := show a ℓ ∈ T from hTB.symm ▸ h₁
    have huδ' : δ • u = a ℓ := huδ
    have hAt : dist (a 0) (a t) = t := by
      rw [ha.dist_eq,dist_comm,Real.dist_eq,sub_zero,abs_of_pos ht.1]
    have hU : dist u (a s) = ℓ - t := by
      calc
        _ = dist (δ • u) (δ • a s) := ((isometry_smul ℍ (δ : SL(2, ℝ))).dist_eq _ _).symm
        _ = _ := by rw [huδ',hδ,dist_comm,hRight]
    have hAs : dist (a s) (a ℓ) = ℓ - s := by
      rw [ha.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr hs.2)]
      ring
    have hMinL := hMin A hA B hB hAB (a 0) h₀ (δ • a 0) hxB
    have hMinR := hMin A hA B hB hAB u hu (a ℓ) h₁
    have hUpperL := dist_triangle (a 0) (a t) (δ • a 0)
    rw [hAt,dist_comm (a t) (δ • a 0),hLeft] at hUpperL
    have hUpperR := dist_triangle u (a s) (a ℓ)
    rw [hU,hAs] at hUpperR
    have heq : t + s = ℓ := by linarith only [hMinL,hMinR,hUpperL,hUpperR]
    have hDist : dist (a 0) (δ • a 0) = ℓ := by linarith only [hMinL,hUpperL,heq]
    have hTriangle : dist (a 0) (a t) + dist (a t) (δ • a 0) = dist (a 0) (δ • a 0) := by
      rw [hAt,dist_comm (a t) (δ • a 0),hLeft,hDist,heq]
    have hR₀ : δ • a 0 ∈ range a :=
      metric_extension_mem_line a ha 0 t ht.1.ne _ hTriangle
    have hRₛ : δ • a s ∈ range a := by rw [hδ]; exact mem_range_self t
    have hLine := smul_line_preserved_of_two_points a ha δ s hs.1.ne' hR₀ hRₛ
    obtain ⟨q,hq⟩ := shift_of_line_preserved Γ a ha δ hLine
    have hq₁ : s + q = t := ha.injective ((hq s).symm.trans hδ)
    have hq₀ : δ • a 0 = a (t - s) := by
      change (δ : SL(2, ℝ)) • a 0 = a (t - s)
      rw [hq 0,zero_add,show q = t - s by linarith only [hq₁]]
    have hIn : t-s ∈ Ioo 0 ℓ := ⟨sub_pos.mpr hst,by linarith only [hs.1,ht.2]⟩
    exact hAway (t-s) hIn (hq₀ ▸ hxB)
  intro s hs t ht he
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hNoRepeat s t hs ht h he
  · exact hNoRepeat t s ht hs h he.symm

/-- A closest original lift arc has no two distinct interior points
identified by the surface projection. -/
theorem closest_lift_arc_projected_interior_injective
    (A B : Set ℍ) (hA : A ∈ liftLines Γ F) (hB : B ∈ liftLines Γ F) (hAB : A ≠ B)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (h₀ : a 0 ∈ A) (h₁ : a ℓ ∈ B)
    (hMin : ∀ U ∈ liftLines Γ F, ∀ V ∈ liftLines Γ F, U ≠ V →
      ∀ x ∈ U, ∀ y ∈ V, ℓ ≤ dist x y) :
    InjOn (OrbitSurface.projection Γ ∘ a) (Ioo 0 ℓ) := by
  have hAway (t : ℝ) (ht : t ∈ Ioo 0 ℓ) : a t ∉ B := by
    intro h
    apply closest_lift_arc_in_cutOpen Γ F A B hA hB hAB a ha ℓ h₀ h₁ hMin t ht
    rw [upstairsCut_eq_union]
    exact mem_iUnion.mpr ⟨B,mem_iUnion.mpr ⟨hB,h⟩⟩
  exact closest_contact_arc_projected_interior_injective Γ (liftLines Γ F) A B hA hB hAB
    (fun δ => translated_liftLine_mem Γ F δ A hA) a ha ℓ h₀ h₁ hAway hMin

/-- On the closed arc, the only remaining possible identification is
between its two endpoints. Distinct original projected endpoints exclude it. -/
theorem closest_lift_arc_projected_injective_of_distinct_ends
    (A B : Set ℍ) (hA : A ∈ liftLines Γ F) (hB : B ∈ liftLines Γ F) (hAB : A ≠ B)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (h₀ : a 0 ∈ A) (h₁ : a ℓ ∈ B)
    (hMin : ∀ U ∈ liftLines Γ F, ∀ V ∈ liftLines Γ F, U ≠ V →
      ∀ x ∈ U, ∀ y ∈ V, ℓ ≤ dist x y)
    (hDistinct : OrbitSurface.projection Γ (a 0) ≠ OrbitSurface.projection Γ (a ℓ)) :
    InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ) := by
  have hCut := closest_lift_arc_in_cutOpen Γ F A B hA hB hAB a ha ℓ h₀ h₁ hMin
  have hInj :=
    closest_lift_arc_projected_interior_injective Γ F A B hA hB hAB a ha ℓ h₀ h₁ hMin
  have hEnd (u : ℝ) (hu : u ∈ Icc 0 ℓ) (hu' : u ∉ Ioo 0 ℓ) : u = 0 ∨ u = ℓ := by
    by_contra h
    push Not at h
    exact hu' ⟨lt_of_le_of_ne hu.1 h.1.symm,lt_of_le_of_ne hu.2 h.2⟩
  have hEndCut (u : ℝ) (hu : u ∈ Icc 0 ℓ) (hu' : u ∉ Ioo 0 ℓ) :
      a u ∈ upstairsCut Γ F := by
    rw [upstairsCut_eq_union]
    rcases hEnd u hu hu' with rfl | rfl
    · exact mem_iUnion.mpr ⟨A,mem_iUnion.mpr ⟨hA,h₀⟩⟩
    · exact mem_iUnion.mpr ⟨B,mem_iUnion.mpr ⟨hB,h₁⟩⟩
  intro s hs t ht he
  have hSame : a s ∈ upstairsCut Γ F ↔ a t ∈ upstairsCut Γ F := by
    change (OrbitSurface.projection Γ ∘ a) s ∈ cutTrace Γ F ↔
      (OrbitSurface.projection Γ ∘ a) t ∈ cutTrace Γ F
    rw [he]
  by_cases hsI : s ∈ Ioo 0 ℓ
  · have htI : t ∈ Ioo 0 ℓ := by
      by_contra ht'
      exact hCut s hsI (hSame.mpr (hEndCut t ht ht'))
    exact hInj hsI htI he
  · have htI : t ∉ Ioo 0 ℓ := fun ht' => hCut t ht' (hSame.mp (hEndCut s hs hsI))
    rcases hEnd s hs hsI with rfl | rfl <;> rcases hEnd t ht htI with rfl | rfl
    · rfl
    · exact (hDistinct he).elim
    · exact (hDistinct he.symm).elim
    · rfl

variable [DiscreteTopology Γ]

private theorem closest_lift_frontier_line
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (z : ℍ) (hz : z ∈ cutOpen Γ F) (A : Set ℍ) (hA : A ∈ liftLines Γ F)
    (x : ℍ) (hx : x ∈ A) (hFront : x ∈ frontier (pieceDomain Γ F z)) :
    A ⊆ frontier (pieceDomain Γ F z) := by
  let C := pieceDomain Γ F z
  obtain ⟨r,hr,hLocal⟩ := cut_line_neighborhood Γ F hs hd A hA x hx
  obtain ⟨P,⟨t,ht⟩,hP⟩ := normalized_complete_boundary C
    (pieceDomain_locallyGeodesicBoundary Γ F hs hd z hz) x hFront
  obtain ⟨c,hc,g,rfl⟩ := hA
  let Q := liftFrame Γ c g
  have hLine : axisLift Γ c g = range (conjugateAxis Q) := axisLift_eq_normalized Γ c g
  have ht₀ : conjugateAxis P t ∈ range (conjugateAxis Q) := hLine ▸ (ht.symm ▸ hx)
  let u := t + r/2
  have hNear : conjugateAxis P u ∈ ball x r := by
    apply mem_ball.mpr
    rw [← ht,(isometry_conjugateAxis P).dist_eq,Real.dist_eq]
    have he : u-t = r/2 := by dsimp only [u]; ring
    rw [he,abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hU : conjugateAxis P u ∈ upstairsCut Γ F :=
    pieceDomain_frontier_subset_cut Γ F z hz (hP (mem_range_self u))
  have hPair : conjugateAxis P u ∈ ball x r ∩ upstairsCut Γ F := ⟨hNear,hU⟩
  rw [hLocal] at hPair
  have hu : conjugateAxis P u ∈ axisLift Γ c g := hPair.2
  have htU : t ≠ u := by dsimp only [u]; linarith only [hr]
  have hLine' := geodesicLine_eq_of_subset P Q
    (geodesicLine_subset_of_two_points P Q htU ht₀ (hLine ▸ hu))
  rwa [hLine,← hLine']

/-- Both nearest-contact lifts are entire boundary walls of the same
original cut component. The open actual arc lies in its interior. -/
theorem closest_lift_arc_has_original_piece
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
    z ∈ cutOpen Γ F ∧ (∀ t ∈ Ioo 0 ℓ, a t ∈ interior (pieceDomain Γ F z)) ∧
      A ⊆ frontier (pieceDomain Γ F z) ∧ B ⊆ frontier (pieceDomain Γ F z) := by
  intro z
  have hCut := closest_lift_arc_in_cutOpen Γ F A B hA hB hAB a ha ℓ h₀ h₁ hMin
  have hMid : ℓ/2 ∈ Ioo 0 ℓ := ⟨half_pos hℓ,half_lt_self hℓ⟩
  have hz : z ∈ cutOpen Γ F := hCut _ hMid
  let U := a '' Ioo 0 ℓ
  have hU : IsPreconnected U := isPreconnected_Ioo.image a ha.continuous.continuousOn
  have hSub : U ⊆ cutComponent Γ F z := hU.subset_connectedComponentIn
    (mem_image_of_mem _ hMid) (by rintro _ ⟨t,ht,rfl⟩; exact hCut t ht)
  have hInside (t : ℝ) (ht : t ∈ Ioo 0 ℓ) : a t ∈ interior (pieceDomain Γ F z) := by
    rw [pieceDomain_interior_eq_component Γ F z hz]
    exact hSub (mem_image_of_mem _ ht)
  have hClosed (t : ℝ) (ht : t ∈ Icc 0 ℓ) : a t ∈ pieceDomain Γ F z := by
    have hcl := (pieceDomain_closed Γ F z).preimage ha.continuous
    have hLim := closure_minimal (show Ioo 0 ℓ ⊆ a ⁻¹' pieceDomain Γ F z from
      fun t ht => show a t ∈ pieceDomain Γ F z from interior_subset (hInside t ht)) hcl
    exact hLim (by rwa [closure_Ioo hℓ.ne])
  have hEnd {V : Set ℍ} (hV : V ∈ liftLines Γ F) (t : ℝ) (ht : t ∈ Icc 0 ℓ)
      (hVt : a t ∈ V) : V ⊆ frontier (pieceDomain Γ F z) := by
    have hOut : a t ∉ cutOpen Γ F := by
      change ¬ a t ∉ upstairsCut Γ F
      rw [upstairsCut_eq_union]
      exact not_not.mpr (mem_iUnion.mpr ⟨V,mem_iUnion.mpr ⟨hV,hVt⟩⟩)
    have hFront : a t ∈ frontier (pieceDomain Γ F z) :=
      (mem_frontier_iff_notMem_interior (hClosed t ht)).mpr (by
        rw [pieceDomain_interior_eq_component Γ F z hz]
        exact fun h => hOut (connectedComponentIn_subset _ _ h))
    exact closest_lift_frontier_line Γ F hs hd z hz V hV (a t) hVt hFront
  exact ⟨hz,hInside,hEnd hA 0 ⟨le_rfl,hℓ.le⟩ h₀,hEnd hB ℓ ⟨hℓ.le,le_rfl⟩ h₁⟩

/-- The first actual multicurve contact gives a geodesic arc with its
interior embedded in the original cut complement. -/
theorem exists_actual_multicurve_contact_arc
    (hF : F.Nonempty) (hNC : ¬ IsCyclic Γ)
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d)) :
    ∃ A ∈ liftLines Γ F, ∃ B ∈ liftLines Γ F, A ≠ B ∧
      ∃ (a : ℝ → ℍ) (ℓ : ℝ), 0 < ℓ ∧ Isometry a ∧ a 0 ∈ A ∧ a ℓ ∈ B ∧
        (∀ U ∈ liftLines Γ F, ∀ V ∈ liftLines Γ F, U ≠ V →
          ∀ x ∈ U, ∀ y ∈ V, ℓ ≤ dist x y) ∧
        (∀ t ∈ Ioo 0 ℓ, a t ∈ cutOpen Γ F) ∧
        InjOn (OrbitSurface.projection Γ ∘ a) (Ioo 0 ℓ) := by
  have hDis := liftLines_pairwise_disjoint Γ F hs hd
  obtain ⟨_,_,_,A,hA,B,hB,hAB,_⟩ := exists_actual_first_multicurve_contact Γ F hF hNC hs hd
  obtain ⟨c,hc,N,hN,hNe,x,hx,y,hy,hPos,hMin⟩ :=
    exists_actual_closest_distinct_lift_pair Γ F hDis ⟨A,hA,B,hB,hAB⟩
  let L := axisLift Γ c 1
  have hL : L ∈ liftLines Γ F := ⟨c,hc,1,rfl⟩
  have hX : x ∈ L := by
    obtain ⟨u,_,hu⟩ := hx
    exact (mem_axisLift Γ c 1 x).mpr ⟨u,by simpa only [one_smul] using hu⟩
  obtain ⟨a,ha,hx₀,hy₁⟩ := exists_oriented_isometric_line x y (dist_pos.mp hPos)
  have ha₀ : a 0 ∈ L := hx₀ ▸ hX
  have ha₁ : a (dist x y) ∈ N := by rwa [hy₁]
  refine ⟨L,hL,N,hN,hNe,a,dist x y,hPos,ha,ha₀,ha₁,hMin,?_,?_⟩
  · exact closest_lift_arc_in_cutOpen Γ F L N hL hN hNe a ha (dist x y) ha₀ ha₁ hMin
  · exact closest_lift_arc_projected_interior_injective Γ F L N hL hN hNe a ha (dist x y)
      ha₀ ha₁ hMin

end WP.Geometry.HyperbolicModel.FiniteCut
