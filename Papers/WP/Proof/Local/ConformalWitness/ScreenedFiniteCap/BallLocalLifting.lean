import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.BallMetricRigidity
import Papers.WP.Proof.Local.V5ActualSLBalls

/-! A pointed isometry of original restricted ambient balls is locally a
true upper-half-plane isometry on the image of each ordinary metric sheet. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.Geometry.HyperbolicModel

variable (Γ Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- Restrict the actual quotient projection to its open upstairs ball
with values in the original closed ambient quotient ball. -/
def upstairsBallProjection {o : ℍ} {r : ℝ} (z : ball o r) :
    AmbientBall Γ (OrbitSurface.projection Γ o) r :=
  ⟨OrbitSurface.projection Γ z.val,
    ((OrbitSurface.dist_projection_le Γ z.val o).trans_lt z.property).le⟩

/-- Apply the actual restricted ambient-ball isometry to the projection
of any point in the corresponding open upstairs ball. -/
def quotientBallRead {o p : ℍ} {r : ℝ}
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r) (z : ball o r) : OrbitSurface Δ :=
  (F (upstairsBallProjection Γ z)).val

omit [IsCancelSMul Γ ℍ] [IsCancelSMul Δ ℍ] in
theorem dist_quotientBallRead {o p : ℍ} {r : ℝ}
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r) (z w : ball o r) :
    dist (quotientBallRead Γ Δ F z) (quotientBallRead Γ Δ F w) =
      dist (OrbitSurface.projection Γ z.val) (OrbitSurface.projection Γ w.val) :=
  F.dist_eq _ _

omit [IsCancelSMul Γ ℍ] [IsCancelSMul Δ ℍ] in
theorem continuous_quotientBallRead {o p : ℍ} {r : ℝ}
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r) :
    Continuous (quotientBallRead Γ Δ F) := by
  apply continuous_subtype_val.comp (F.continuous.comp ?_)
  exact ((OrbitSurface.continuous_projection Γ).comp continuous_subtype_val).subtype_mk _

/-- The pointed ambient-ball metric supplies an actual local lift through
any chosen representative of an interior image point. -/
theorem quotientBallRead_local_lift {o p : ℍ} {r : ℝ}
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r) (z : ball o r) (q : ℍ)
    (hq : OrbitSurface.projection Δ q = quotientBallRead Γ Δ F z) :
    ∃ s > 0, ∃ hsub : ball z.val s ⊆ ball o r, ∃ E : ℍ ≃ᵢ ℍ,
      E z.val = q ∧ ∀ y : ball z.val s,
        OrbitSurface.projection Δ (E y.val) = quotientBallRead Γ Δ F ⟨y.val, hsub y.property⟩ := by
  obtain ⟨a, ha, hA⟩ := OrbitSurface.exists_ball_projection_isometry Γ z.val
  obtain ⟨b, hb, hB⟩ := OrbitSurface.exists_ball_projection_isometry Δ q
  obtain ⟨e, he, heU⟩ := Metric.isOpen_iff.mp isOpen_ball z.val z.property
  let s := min e (min a b)
  have hs : 0 < s := lt_min he (lt_min ha hb)
  have hsub : ball z.val s ⊆ ball o r := (ball_subset_ball (min_le_left e _)).trans heU
  have hsa : s ≤ a := (min_le_right e _).trans (min_le_left a b)
  have hsb : s ≤ b := (min_le_right e _).trans (min_le_right a b)
  let incl (y : ball z.val s) : ball o r := ⟨y.val, hsub y.property⟩
  have hinc : ∀ y : ball z.val s, quotientBallRead Γ Δ F (incl y) ∈
      OrbitSurface.projection Δ '' ball q b := by
    intro y
    rw [OrbitSurface.image_ball_projection, Metric.mem_ball, hq, dist_quotientBallRead]
    exact ((OrbitSurface.dist_projection_le Γ y.val z.val).trans_lt y.property).trans_le hsb
  choose f hf hfproj using hinc
  have hF : Isometry f := by
    apply Isometry.of_dist_eq
    intro y w
    have h₁ : dist (f y) (f w) =
        dist (OrbitSurface.projection Δ (f y)) (OrbitSurface.projection Δ (f w)) :=
      (hB.dist_eq ⟨f y, hf y⟩ ⟨f w, hf w⟩).symm
    have h₂ : dist (OrbitSurface.projection Γ y.val) (OrbitSurface.projection Γ w.val) =
        dist y w :=
      hA.dist_eq ⟨y.val, ball_subset_ball hsa y.property⟩ ⟨w.val, ball_subset_ball hsa w.property⟩
    rwa [h₁, hfproj, hfproj, dist_quotientBallRead]
  obtain ⟨E, hE⟩ := hyperbolic_isometry_extends_open isOpen_ball f hF
  refine ⟨s, hs, hsub, E, ?_, ?_⟩
  · have hl := hE ⟨z.val, mem_ball_self hs⟩
    have hp := hfproj ⟨z.val, mem_ball_self hs⟩
    rw [← hl] at hp
    have hzE : E z.val ∈ ball q b := by
      rw [hl]
      exact hf ⟨z.val, mem_ball_self hs⟩
    have hEq : (⟨E z.val, hzE⟩ : ball q b) = ⟨q, mem_ball_self hb⟩ :=
      hB.injective (hp.trans hq.symm)
    exact congrArg Subtype.val hEq
  · intro y
    rw [hE y, hfproj]

private theorem preconnectedSpace_cover_ball (o : ℍ) (r : ℝ) :
    PreconnectedSpace (ball o r) := by
  apply isPreconnected_iff_preconnectedSpace.mp
  apply UpperHalfPlane.isEmbedding_coe.isInducing.isPreconnected_image.mp
  rw [UpperHalfPlane.image_coe_ball]
  exact (convex_ball _ _).isPreconnected

/-- An original pointed quotient-ball isometry has one common upstairs
isometry on the entire interior ball. The same global isometry is used
across all local sheets, including those beyond the injectivity radius. -/
theorem quotientBallRead_global_lift {o p : ℍ} {r : ℝ} (hr : 0 < r)
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r)
    (hF : F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
      ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le) :
    ∃ E : ℍ ≃ᵢ ℍ, E o = p ∧
      ∀ z : ball o r, OrbitSurface.projection Δ (E z.val) = quotientBallRead Γ Δ F z := by
  let U := ball o r
  let z₀ : U := ⟨o, mem_ball_self hr⟩
  have hπ : OrbitSurface.projection Δ p = quotientBallRead Γ Δ F z₀ :=
    (congrArg Subtype.val hF).symm
  obtain ⟨s, hs, hsub, E, hE₀, hEs⟩ := quotientBallRead_local_lift Γ Δ F z₀ p hπ
  let C : Set U := {z | OrbitSurface.projection Δ (E z.val) = quotientBallRead Γ Δ F z}
  have hC : IsClosed C := isClosed_eq
    (((OrbitSurface.continuous_projection Δ).comp E.continuous).comp continuous_subtype_val)
    (continuous_quotientBallRead Γ Δ F)
  let : PreconnectedSpace U := preconnectedSpace_cover_ball o r
  have hclosed : IsClosed (interior C) := by
    rw [← closure_eq_iff_isClosed]
    apply Subset.antisymm ?_ subset_closure
    intro z hz
    have hzC : z ∈ C := closure_minimal interior_subset hC hz
    obtain ⟨a, ha, haU, G, hGz, hGa⟩ := quotientBallRead_local_lift Γ Δ F z (E z.val) hzC
    obtain ⟨b, hb, hi⟩ := OrbitSurface.exists_ball_projection_isometry Δ (E z.val)
    let W := ball z.val a ∩ (E ⁻¹' ball (E z.val) b) ∩ (G ⁻¹' ball (E z.val) b)
    have hW : IsOpen W :=
      (isOpen_ball.inter (isOpen_ball.preimage E.continuous)).inter
        (isOpen_ball.preimage G.continuous)
    have hzW : z.val ∈ W := ⟨⟨mem_ball_self ha, mem_ball_self hb⟩,
      by simpa only [mem_preimage, hGz] using mem_ball_self hb⟩
    let V : Set U := Subtype.val ⁻¹' W
    have hVOpen : IsOpen V := hW.preimage continuous_subtype_val
    obtain ⟨w, hwV, hwC⟩ := mem_closure_iff_nhds.mp hz V (hVOpen.mem_nhds hzW)
    let T := W ∩ ((Subtype.val : U → ℍ) '' interior C)
    have hT : IsOpen T := hW.inter
      (isOpen_ball.isOpenMap_subtype_val _ isOpen_interior)
    have hTne : T.Nonempty := ⟨w.val, hwV, ⟨w, hwC, rfl⟩⟩
    have hEG : (fun x : ℍ => E x) = fun x => G x := by
      apply hyperbolic_isometry_ext_of_eqOn_open _ _ E.isometry G.isometry hT hTne
      intro u hu
      obtain ⟨huW, wu, hwu, rfl⟩ := hu
      have hEw : wu ∈ C := (interior_subset : interior C ⊆ C) hwu
      have hGw := hGa ⟨wu.val, huW.1.1⟩
      exact congrArg Subtype.val (hi.injective
        (hEw.trans hGw.symm : OrbitSurface.projection Δ (E wu.val) =
          OrbitSurface.projection Δ (G wu.val)) :
        (⟨E wu.val, huW.1.2⟩ : ball (E z.val) b) = ⟨G wu.val, huW.2⟩)
    have hVC : V ⊆ C := by
      intro w hw
      have hw' : w.val ∈ ball z.val a := hw.1.1
      have he := hGa ⟨w.val, hw'⟩
      change OrbitSurface.projection Δ (E w.val) = _
      have h := congrFun hEG w.val
      change E w.val = G w.val at h
      rwa [h]
    exact interior_maximal hVC hVOpen hzW
  have hz₀ : z₀ ∈ interior C := by
    let V : Set U := Subtype.val ⁻¹' ball z₀.val s
    have hV : IsOpen V := isOpen_ball.preimage continuous_subtype_val
    have hVC : V ⊆ C := fun w hw => hEs ⟨w.val, hw⟩
    exact interior_maximal hVC hV (mem_ball_self hs)
  have hall : interior C = univ := (show IsClopen (interior C) from
    ⟨hclosed, isOpen_interior⟩).eq_univ ⟨z₀, hz₀⟩
  refine ⟨E, hE₀, fun z => (interior_subset : interior C ⊆ C) ?_⟩
  rw [hall]
  exact mem_univ z

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
