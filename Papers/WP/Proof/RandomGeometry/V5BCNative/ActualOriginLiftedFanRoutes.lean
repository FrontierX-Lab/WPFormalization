import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginQuotientFanHomeomorph

/-! Actual paths across the physical sides connect the universal fan cells,
including a base cell to every one of its original deck translates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

/-- One transition in the actual universal fan runs across a common side
in the finite physical disk. -/
def ActualOriginLiftedFanStep (t u : ActualOriginLiftedFanCell S i) : Prop :=
  t ≠ u ∧ ∃ a b c d : ℂ, 0 < orient a b c ∧ 0 < orient b a d ∧
    actualOriginLiftedFanTriangle S i t = convexHull ℝ ({a,b,c} : Set ℂ) ∧
    actualOriginLiftedFanTriangle S i u = convexHull ℝ ({b,a,d} : Set ℂ) ∧
    ∃ q ∈ openSegment ℝ a b, ‖q‖ < 1

private theorem actual_origin_lifted_fan_cell_has_finite_point (t : ActualOriginLiftedFanCell S i) :
    ∃ z : ℍ, klein z ∈ actualOriginLiftedFanTriangle S i t := by
  let Q := actualOriginLiftedFanFrame S i t
  let G := Matrix.SpecialLinearGroup.mapGL ℝ Q
  let a := (actualOriginQuotientFanPair S i t.1).1
  let b := (actualOriginQuotientFanPair S i t.1).2
  let A := kleinAction G (finiteKleinIdeal a)
  let B := kleinAction G (finiteKleinIdeal b)
  let C := kleinAction G Complex.I
  have hab : a < b := actual_origin_quotient_fan_pair_lt S i t.1
  have hOri : 0 < orient A B C := by
    have he := (kleinAction_orient_sign_closed G _ _ Complex.I
      (finiteKleinIdeal_norm a).le (finiteKleinIdeal_norm b).le (by simp)).1
    rw [show G.val.det = 1 from Q.det_coe,one_pow,one_mul] at he
    apply he.mpr
    rw [orient_finiteIdeal_pair_infty]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hab)) (by positivity)
  have hAB : A ≠ B := by
    intro he
    rw [he] at hOri
    simp [orient] at hOri
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let u := midpoint ℝ A B
  have hU := midpoint_mem_openSegment (𝕜 := ℝ) A B
  have hIn : u ∈ ball (0 : ℂ) 1 := by
    simpa only [interior_closedBall'] using (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset
      (kleinAction_maps_closedDisk G (by simpa using (finiteKleinIdeal_norm a).le))
      (kleinAction_maps_closedDisk G (by simpa using (finiteKleinIdeal_norm b).le)) hAB hU
  let z := kleinHomeomorph.symm ⟨u,hIn⟩
  have hz : klein z = u := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)
  refine ⟨z,?_⟩
  rw [hz]
  apply convexHull_mono (show ({A,B} : Set ℂ) ⊆ {A,B,C} from by
    rintro _ (rfl | rfl) <;> simp)
  rw [convexHull_pair]
  exact openSegment_subset_segment ℝ _ _ hU

/-- Every true deck translate is reachable by finitely many actual paired
physical sides. This applies to the chosen marked generators themselves. -/
theorem actual_origin_lifted_fan_side_routes
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area S.lift.group univ ≠ ⊤)
    (t u : ActualOriginLiftedFanCell S i) :
    Relation.ReflTransGen (ActualOriginLiftedFanStep S i) t u := by
  classical
  let T (a : ActualOriginLiftedFanCell S i) :=
    {z : ℍ | klein z ∈ actualOriginLiftedFanTriangle S i a}
  let R a := Relation.ReflTransGen (ActualOriginLiftedFanStep S i) t a
  let L := ⋃ a, if R a then T a else ∅
  let M := ⋃ a, if R a then ∅ else T a
  have hT (a : ActualOriginLiftedFanCell S i) : IsClosed (T a) := by
    change IsClosed (klein ⁻¹' actualOriginLiftedFanTriangle S i a)
    apply IsClosed.preimage continuous_klein
    unfold actualOriginLiftedFanTriangle actualOriginFramedFanTriangle
    exact ((Set.toFinite (_ : Set ℂ)).isCompact_convexHull ℝ).isClosed
  have hLoc := actual_origin_lifted_fan_locally_finite_upstairs S i
  have hL : IsClosed L := by
    apply (hLoc.subset (fun a => by by_cases he : R a <;> simp [he,T])).isClosed_iUnion
    intro a
    by_cases he : R a <;> simp [he,hT a]
  have hM : IsClosed M := by
    apply (hLoc.subset (fun a => by by_cases he : R a <;> simp [he,T])).isClosed_iUnion
    intro a
    by_cases he : R a <;> simp [he,hT a]
  have hCover (z : ℍ) : ∃ a, z ∈ T a := by
    obtain ⟨a,ha⟩ := mem_iUnion.mp
      (actual_origin_lifted_fan_cover S i hf (by simpa using klein_norm_lt_one z))
    exact ⟨a,ha⟩
  have hDis : Disjoint L M := by
    apply Set.disjoint_left.mpr
    rintro z hz hz'
    obtain ⟨a,ha⟩ := mem_iUnion.mp hz
    obtain ⟨b,hb⟩ := mem_iUnion.mp hz'
    have hRa : R a := by by_contra h; simp [h] at ha
    have hRb : ¬ R b := by intro h; simp [h] at hb
    simp only [ite_eq_left hRa] at ha
    simp only [ite_eq_right hRb] at hb
    have hab : a ≠ b := fun h => hRb (h ▸ hRa)
    obtain ⟨v,w,x,y,hA,hB,hSeg,hAtri,hBtri⟩ := actual_origin_lifted_fan_contact_is_paired_side S i
      a b hab (klein z) (klein_norm_lt_one z) ha hb
    exact hRb (hRa.tail ⟨hab,v,w,x,y,hA,hB,hAtri,hBtri,klein z,hSeg,klein_norm_lt_one z⟩)
  have hUnion : L ∪ M = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨a,ha⟩ := hCover z
    by_cases he : R a
    · exact Or.inl (mem_iUnion.mpr ⟨a,by simpa only [ite_eq_left he] using ha⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨a,by simpa only [ite_eq_right he] using ha⟩)
  have he : M = Lᶜ := by
    ext z
    constructor
    · exact fun hm hl => Set.disjoint_left.mp hDis hl hm
    · intro hn
      have h := hUnion.symm ▸ mem_univ z
      exact h.resolve_left hn
  have hOpen : IsOpen L := isClosed_compl_iff.mp (he ▸ hM)
  have hT₀ := actual_origin_lifted_fan_cell_has_finite_point S i t
  have hLne : L.Nonempty := by
    obtain ⟨z,hz⟩ := hT₀
    have hRt : R t := Relation.ReflTransGen.refl
    exact ⟨z,mem_iUnion.mpr ⟨t,by simpa only [ite_eq_left hRt] using (show z ∈ T t from hz)⟩⟩
  let _ : PreconnectedSpace (ball (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) 1).isPreconnected
  let _ : PreconnectedSpace ℍ := ⟨by
    rw [←kleinHomeomorph.symm.surjective.range_eq]
    exact isPreconnected_range kleinHomeomorph.symm.continuous⟩
  have hAll : L = univ := IsClopen.eq_univ ⟨hL,hOpen⟩ hLne
  by_contra hRu
  obtain ⟨z,hz⟩ := actual_origin_lifted_fan_cell_has_finite_point S i u
  have hzM : z ∈ M := mem_iUnion.mpr
    ⟨u,by simpa only [ite_eq_right (show ¬ R u from hRu)] using (show z ∈ T u from hz)⟩
  exact Set.disjoint_left.mp hDis (hAll.symm ▸ mem_univ z) hzM

end WP.V5.Brownian.BC
