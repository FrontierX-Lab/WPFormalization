import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginQuotientFanLocallyFinite
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalIdealTrianglePairing

/-! The actual deck translates give a locally finite physical triangulation
upstairs, with opposite side pairing in the original deck group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Pointwise
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.EuclideanConvexFan
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "π" => OrbitSurface.projection S.lift.group

/-- A true quotient fan triangle and one of its original deck translates. -/
abbrev ActualOriginLiftedFanCell := ActualOriginQuotientFanCell S i × Γ

/-- The original physical frame after deck translation. -/
def actualOriginLiftedFanFrame (t : ActualOriginLiftedFanCell S i) : SL(2, ℝ) :=
  (t.2 : SL(2, ℝ)) * actualOriginQuotientFanFrame S i t.1

/-- The true vertices of the lifted physical frame. -/
def actualOriginLiftedFanVertex (t : ActualOriginLiftedFanCell S i) : Fin 3 → ℂ :=
  let L := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (actualOriginLiftedFanFrame S i t))
  let ab := actualOriginQuotientFanPair S i t.1
  ![L (finiteKleinIdeal ab.1), L (finiteKleinIdeal ab.2), L Complex.I]

/-- The actual upper-half-plane lift in the original Klein plane. -/
def actualOriginLiftedFanTriangle (t : ActualOriginLiftedFanCell S i) : Set ℂ :=
  actualOriginFramedFanTriangle (actualOriginLiftedFanFrame S i t)
    (actualOriginQuotientFanPair S i t.1).1 (actualOriginQuotientFanPair S i t.1).2

/-- The framed ideal hull is exactly the original deck translate of its physical cell. -/
theorem actual_origin_lifted_fan_closed_eq_smul (t : ActualOriginLiftedFanCell S i) :
    {z : ℍ | klein z ∈ actualOriginLiftedFanTriangle S i t} = t.2 •
      {z : ℍ | klein z ∈ convexHull ℝ (range (actualOriginQuotientFanVertex S i t.1))} := by
  let g := t.2
  let A := (g : SL(2, ℝ))
  let G := Matrix.SpecialLinearGroup.mapGL ℝ A
  let Q := actualOriginQuotientFanFrame S i t.1
  let a := (actualOriginQuotientFanPair S i t.1).1
  let b := (actualOriginQuotientFanPair S i t.1).2
  let F := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
  let C : Set ℂ := {F (finiteKleinIdeal a),F (finiteKleinIdeal b),F Complex.I}
  have hC : C ⊆ closedBall (0 : ℂ) 1 := by
    rintro u (rfl | rfl | rfl) <;> apply kleinAction_maps_closedDisk
    · simpa using (finiteKleinIdeal_norm a).le
    · simpa using (finiteKleinIdeal_norm b).le
    · simp
  have hMove : kleinAction G '' convexHull ℝ C = actualOriginLiftedFanTriangle S i t := by
    rw [kleinAction_image_convexHull_closed_exact _ _ hC]
    change convexHull ℝ (kleinAction G ''
      ({F (finiteKleinIdeal a),F (finiteKleinIdeal b),F Complex.I} : Set ℂ)) = _
    rw [image_insert_eq,image_insert_eq,image_singleton,←slKleinAction_mul_closed A Q
      (by simpa using (finiteKleinIdeal_norm a).le),←slKleinAction_mul_closed A Q
      (by simpa using (finiteKleinIdeal_norm b).le),←slKleinAction_mul_closed A Q (by simp)]
    rfl
  rw [←actual_origin_quotient_fan_triangle_eq_hull S i t.1,←hMove]
  ext z
  change (∃ u ∈ convexHull ℝ C, kleinAction G u = klein z) ↔
    ∃ w : ℍ, klein w ∈ convexHull ℝ C ∧ g • w = z
  constructor
  · rintro ⟨u,hu,he⟩
    let w := g⁻¹ • z
    have hw : g • w = z := smul_inv_smul g z
    have hK : klein w = u := by
      apply kleinAction_injOn_closedDisk G (by simpa using (klein_norm_lt_one w).le)
        (convexHull_min hC (convex_closedBall _ _) hu)
      rw [kleinAction_klein,he]
      exact congrArg klein hw
    exact ⟨w,hK.symm ▸ hu,hw⟩
  · rintro ⟨w,hw,he⟩
    refine ⟨klein w,hw,?_⟩
    rw [kleinAction_klein]
    exact congrArg klein he

private theorem actual_origin_lifted_fan_open_eq_smul (t : ActualOriginLiftedFanCell S i) :
    {z : ℍ | klein z ∈ interior (actualOriginLiftedFanTriangle S i t)} =
      t.2 • actualOriginQuotientFanInterior S i t.1 := by
  let Q := actualOriginQuotientFanFrame S i t.1
  let A := (t.2 : SL(2, ℝ))
  let a := (actualOriginQuotientFanPair S i t.1).1
  let b := (actualOriginQuotientFanPair S i t.1).2
  have hab : a < b := actual_origin_quotient_fan_pair_lt S i t.1
  change {z : ℍ | klein z ∈ interior (actualOriginFramedFanTriangle (A * Q) a b)} =
    (fun z : ℍ => t.2 • z) '' {z : ℍ | klein z ∈ interior (actualOriginFramedFanTriangle Q a b)}
  unfold actualOriginFramedFanTriangle
  rw [actual_origin_moebius_ideal_triangle_interior (A * Q) a b hab,
    actual_origin_moebius_ideal_triangle_interior Q a b hab,image_image]
  congr 1
  funext z
  exact mul_smul A Q z

/-- The true translated fan covers the full actual open physical disk. -/
theorem actual_origin_lifted_fan_cover
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤) :
    ball (0 : ℂ) 1 ⊆ ⋃ t, actualOriginLiftedFanTriangle S i t := by
  intro u hu
  let z := kleinHomeomorph.symm ⟨u,hu⟩
  have hz : klein z = u := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)
  obtain ⟨t,w,hw,hIn⟩ := actual_origin_quotient_fan_closed_cover S i hf (π z)
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ w z).mp hw
  apply mem_iUnion.mpr
  refine ⟨(t,g),?_⟩
  have hMem : z ∈ (g • {w : ℍ | klein w ∈
      convexHull ℝ (range (actualOriginQuotientFanVertex S i t))}) :=
    ⟨w,(actual_origin_quotient_fan_triangle_eq_hull S i t) ▸ hIn,hg⟩
  rw [←actual_origin_lifted_fan_closed_eq_smul S i (t,g)] at hMem
  exact hz ▸ hMem

/-- Distinct actual translated open triangles are disjoint in the same universal lift. -/
theorem actual_origin_lifted_fan_interiors_pairwise :
    Pairwise (fun t u : ActualOriginLiftedFanCell S i =>
      Disjoint (interior (actualOriginLiftedFanTriangle S i t))
        (interior (actualOriginLiftedFanTriangle S i u))) := by
  let _ := S.discrete
  let _ := S.free
  intro t u hne
  apply Set.disjoint_left.mpr
  intro q hq hq'
  have hqD : q ∈ ball (0 : ℂ) 1 := by
    rw [←interior_closedBall']
    apply interior_mono _ hq
    change convexHull ℝ (_ : Set ℂ) ⊆ _
    apply convexHull_min _ (convex_closedBall (0 : ℂ) 1)
    rintro z (rfl | rfl | rfl) <;> apply kleinAction_maps_closedDisk
    · simpa using (finiteKleinIdeal_norm _).le
    · simpa using (finiteKleinIdeal_norm _).le
    · simp
  let z := kleinHomeomorph.symm ⟨q,hqD⟩
  have hz : klein z = q := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)
  have htz : z ∈ {z : ℍ | klein z ∈ interior (actualOriginLiftedFanTriangle S i t)} := by
    rw [mem_ofPred_eq]
    rwa [hz]
  have huz : z ∈ {z : ℍ | klein z ∈ interior (actualOriginLiftedFanTriangle S i u)} := by
    rw [mem_ofPred_eq]
    rwa [hz]
  rw [actual_origin_lifted_fan_open_eq_smul S i t] at htz
  rw [actual_origin_lifted_fan_open_eq_smul S i u] at huz
  obtain ⟨x,hx,hX⟩ := htz
  obtain ⟨y,hy,hY⟩ := huz
  have hpx : π x = π z := by rw [←hX,OrbitSurface.projection_smul]
  have hpy : π y = π z := by rw [←hY,OrbitSurface.projection_smul]
  rcases t with ⟨s,g⟩
  rcases u with ⟨t,h⟩
  by_cases he : s = t
  · subst t
    have hxy := actual_origin_quotient_fan_interior_projection_injective S i s hx hy
      (hpx.trans hpy.symm)
    subst y
    apply hne
    exact Prod.ext rfl (IsCancelSMul.right_cancel g h x (hX.trans hY.symm))
  · exact Set.disjoint_left.mp (actual_origin_quotient_fan_projected_interiors_pairwise S i he)
      ⟨x,hx,hpx⟩ ⟨y,hy,hpy⟩

/-- Compact subsets of the original finite disk meet only finitely many true lifted cells. -/
theorem actual_origin_lifted_fan_locally_finite (K : Set ℂ) (hK : IsCompact K)
    (hKD : K ⊆ ball (0 : ℂ) 1) :
    {t : ActualOriginLiftedFanCell S i |
      (actualOriginLiftedFanTriangle S i t ∩ K).Nonempty}.Finite := by
  let B := kleinHomeomorph.symm '' ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' K)
  have hB : IsCompact B := (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    hK (fun u hu => ⟨⟨u,hKD hu⟩,rfl⟩)).image kleinHomeomorph.symm.continuous
  let _ := actual_origin_quotient_fan_cells_finite S i
  let L (t : ActualOriginQuotientFanCell S i) := {g : Γ | ((g • {z : ℍ | klein z ∈
    convexHull ℝ (range (actualOriginQuotientFanVertex S i t))}) ∩ B).Nonempty}
  have hF : (⋃ t, (fun g : Γ => (t,g)) '' L t).Finite :=
    finite_iUnion fun t => (actual_origin_quotient_fan_compact_meets_finitely_many_translates
      S i t B hB).image _
  apply hF.subset
  rintro ⟨t,g⟩ ⟨q,hq,hqK⟩
  let z := kleinHomeomorph.symm ⟨q,hKD hqK⟩
  have hz : klein z = q := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)
  have ht : z ∈ {z : ℍ | klein z ∈ actualOriginLiftedFanTriangle S i (t,g)} := by
    rw [mem_ofPred_eq]
    rwa [hz]
  rw [actual_origin_lifted_fan_closed_eq_smul] at ht
  exact mem_iUnion.mpr ⟨t,g,⟨z,ht,⟨⟨q,hKD hqK⟩,hqK,rfl⟩⟩,rfl⟩

/-- Each original lifted side has its actual opposite physical triangle. -/
theorem actual_origin_lifted_fan_side_paired
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (t : ActualOriginLiftedFanCell S i) (a b c : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hPos : 0 < orient a b c)
    (hT : actualOriginLiftedFanTriangle S i t = convexHull ℝ ({a,b,c} : Set ℂ)) :
    ∃ u d, actualOriginLiftedFanTriangle S i u = convexHull ℝ ({b,a,d} : Set ℂ) ∧
      0 < orient b a d := by
  apply physical_ideal_triangle_side_has_opposite (actualOriginLiftedFanTriangle S i)
    (actualOriginLiftedFanVertex S i) (fun _ => rfl) _ _
    (actual_origin_lifted_fan_cover S i hf) (actual_origin_lifted_fan_interiors_pairwise S i)
    (actual_origin_lifted_fan_locally_finite S i) t a b c ha hb hPos hT
  · intro u k
    let G := Matrix.SpecialLinearGroup.mapGL ℝ (actualOriginLiftedFanFrame S i u)
    let ab := actualOriginQuotientFanPair S i u.1
    fin_cases k
    · exact (kleinAction_norm_one_iff G (finiteKleinIdeal_norm ab.1).le).mpr
        (finiteKleinIdeal_norm _)
    · exact (kleinAction_norm_one_iff G (finiteKleinIdeal_norm ab.2).le).mpr
        (finiteKleinIdeal_norm _)
    · exact (kleinAction_norm_one_iff G (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp)
  · intro u
    let Q := actualOriginLiftedFanFrame S i u
    let G := Matrix.SpecialLinearGroup.mapGL ℝ Q
    let ab := actualOriginQuotientFanPair S i u.1
    change 0 < orient (kleinAction G (finiteKleinIdeal ab.1))
      (kleinAction G (finiteKleinIdeal ab.2)) (kleinAction G Complex.I)
    have he := (kleinAction_orient_sign_closed G _ _ Complex.I
      (finiteKleinIdeal_norm ab.1).le (finiteKleinIdeal_norm ab.2).le (by simp)).1
    rw [show G.val.det = 1 from Q.det_coe,one_pow,one_mul] at he
    apply he.mpr
    rw [orient_finiteIdeal_pair_infty]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr (actual_origin_quotient_fan_pair_lt S i u.1)))
      (by positivity)

end WP.V5.Brownian.BC
