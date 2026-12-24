import Papers.WP.Proof.Geometry.ActualCuspBoundaryStabilizer
import Papers.WP.Proof.Geometry.ActualFiniteCornerGerm
import Papers.WP.Proof.Geometry.PlanarConeLinkBoundary

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Matrix
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.EuclideanConvexFan WP.Geometry.CircularSectors WP.Geometry.CornerCones
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicGaussBonnet

/-- Exact positive-cone transport for an arbitrary actual closed-disk base, including
ideal bases. It uses the original determinant sign identity, without a fictitious tangent. -/
theorem slKleinAction_cone_iff_closed (S : SL(2, ℝ)) (c a b x : ℂ)
    (hc : ‖c‖ ≤ 1) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    (hab : 0 < cross (a - c) (b - c)) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) x -
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) c ∈ positiveCone
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) a -
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) c)
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) b -
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) c) ↔
      x-c ∈ positiveCone (a - c) (b - c) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ S
  have hd : g.val.det = 1 := by simp [g]
  have hp : 0 < cross (kleinAction g a-kleinAction g c)
      (kleinAction g b-kleinAction g c) := by
    apply (kleinAction_orient_sign_closed g c a b hc ha hb).1.mpr
    simpa only [hd, one_pow, one_mul] using (show 0 < orient c a b from hab)
  have hn (u v w : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
      0 ≤ orient (kleinAction g u) (kleinAction g v) (kleinAction g w) ↔
        0 ≤ orient u v w := by
    rw [← not_lt, ← not_lt]
    apply not_congr
    simpa only [hd, one_pow, one_mul] using
      (kleinAction_orient_sign_closed g u v w hu hv hw).2
  rw [positiveCone_cross_iff _ _ _ hp, positiveCone_cross_iff _ _ _ hab]
  exact and_congr (hn c a x hc ha hx) (by
    have hh := hn c x b hc hx hb
    exact hh)

def idealVerticalCoordinate (w : ℂ) : ℝ := w.re / (1-w.im)

theorem im_lt_one_of_closed_disk_ne_I (w : ℂ) (hw : ‖w‖ ≤ 1) (hne : w ≠ Complex.I) :
    w.im < 1 := by
  have hi : w.im ≤ 1 := (Complex.im_le_norm w).trans hw
  apply hi.lt_of_ne
  intro he
  have hs : w.re^2+w.im^2 ≤ 1 := by
    have hh : Complex.normSq w ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg w]
    simpa only [Complex.normSq_apply, pow_two] using hh
  have hr : w.re = 0 := by rw [he] at hs; nlinarith [sq_nonneg w.re]
  exact hne (Complex.ext (by simpa using hr) (by simpa using he))

/-- Two actual distinct ideal-corner supports have a strictly positive horizontal width. -/
theorem idealVerticalCoordinate_lt (a b : ℂ) (ha : a.im < 1) (hb : b.im < 1)
    (hab : 0 < cross (a - Complex.I) (b - Complex.I)) :
    idealVerticalCoordinate a < idealVerticalCoordinate b := by
  have hda : 0 < 1-a.im := sub_pos.mpr ha
  have hdb : 0 < 1-b.im := sub_pos.mpr hb
  apply (div_lt_div_iff₀ hda hdb).mpr
  dsimp only [cross] at hab
  simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, sub_zero] at hab
  nlinarith

/-- The real cone between those two supports is exactly a genuine vertical strip in
original upper-half-plane coordinates; the other support endpoints may be ideal. -/
theorem ideal_cone_iff_vertical_strip (a b : ℂ) (ha : a.im < 1) (hb : b.im < 1)
    (hab : 0 < cross (a - Complex.I) (b - Complex.I)) (z : ℍ) :
    klein z - Complex.I ∈ positiveCone (a - Complex.I) (b - Complex.I) ↔
      idealVerticalCoordinate a ≤ z.re ∧ z.re ≤ idealVerticalCoordinate b := by
  have hda : 0 < 1-a.im := sub_pos.mpr ha
  have hdb : 0 < 1-b.im := sub_pos.mpr hb
  have hD := kleinDenom_pos z
  have hl : cross (a - Complex.I) (klein z - Complex.I) =
      (2*(1-a.im)/kleinDenom z) * (z.re-idealVerticalCoordinate a) := by
    unfold cross idealVerticalCoordinate klein
    simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, sub_zero]
    field_simp
    dsimp only [kleinDenom]
    ring
  have hr : cross (klein z - Complex.I) (b - Complex.I) =
      (2*(1-b.im)/kleinDenom z) * (idealVerticalCoordinate b-z.re) := by
    unfold cross idealVerticalCoordinate klein
    simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, sub_zero]
    field_simp
    dsimp only [kleinDenom]
    ring
  rw [positiveCone_cross_iff _ _ _ hab, hl, hr,
    mul_nonneg_iff_of_pos_left (div_pos (mul_pos (by norm_num) hda) hD),
    mul_nonneg_iff_of_pos_left (div_pos (mul_pos (by norm_num) hdb) hD)]
  exact and_congr sub_nonneg sub_nonneg

/-- Uniformly in its actual real coordinate, an actual high point enters every genuine
Klein neighborhood of infinity. -/
theorem exists_height_klein_near_I (ε : ℝ) (hε : 0 < ε) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ z : ℍ, Y < z.im → klein z ∈ ball Complex.I ε := by
  have hdist (z : ℍ) : dist (klein z) Complex.I ^ 2 ≤ 4/z.im^2 := by
    have he : dist (klein z) Complex.I ^ 2 = 4*(z.re^2+1)/kleinDenom z^2 := by
      rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.I_re,
        Complex.I_im, sub_zero, klein]
      dsimp only [kleinDenom]
      field_simp [show z.re^2 + z.im^2 + 1 ≠ 0 by positivity]
      ring
    rw [he]
    apply (div_le_div_iff₀ (sq_pos_of_pos (kleinDenom_pos z)) (sq_pos_of_pos z.im_pos)).mpr
    have hmul : 0 ≤ (z.re^2+1)*z.im^2 := by positivity
    dsimp only [kleinDenom]
    nlinarith [sq_nonneg (z.re^2+1), sq_nonneg (z.im^2)]
  refine ⟨2/ε+1, by positivity, ?_⟩
  intro z hz
  have hy : 2 < ε*z.im := by
    have hh : 2/ε < z.im := by linarith
    have hh' := (div_lt_iff₀ hε).mp hh
    nlinarith
  have hs : 4 < ε^2*z.im^2 := by nlinarith [sq_nonneg (ε*z.im-2)]
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  exact lt_of_le_of_lt (hdist z) ((div_lt_iff₀ (sq_pos_of_pos z.im_pos)).mpr hs)

end WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicDirichlet

/-- The real coordinate of the actual next support in the actual cusp frame. -/
def idealCornerLeft (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ)) : ℝ :=
  idealVerticalCoordinate (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹)
    (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)))

/-- The real coordinate of the actual previous support in the same actual cusp frame. -/
def idealCornerRight (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ)) : ℝ :=
  idealVerticalCoordinate (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹)
    (orderedDirichletVertex Γ o F hD ((finRotate (dirichletVertices Γ o F).card).symm i)))

/-- The two ORIGINAL neighboring supports give an exact positive-width high strip.
The actual ideal cone germ, SL orientation and genuine uniform height neighborhood prove
this, rather than assuming a finite-sided cusp chart or any strip equality. -/
theorem exists_ideal_corner_high_strip (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hPole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) :
    idealCornerLeft Γ o F hD i P < idealCornerRight Γ o F hD i P ∧
      ∃ Y : ℝ, 0 < Y ∧ ∀ z : ℍ, Y < (P⁻¹ • z).im →
        (z ∈ dirichletCell Γ o ↔
          idealCornerLeft Γ o F hD i P ≤ (P⁻¹ • z).re ∧
            (P⁻¹ • z).re ≤ idealCornerRight Γ o F hD i P) := by
  let p := orderedDirichletVertex Γ o F hD
  let next := finRotate (dirichletVertices Γ o F).card
  let g := Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹
  let a := kleinAction g (p (next i))
  let b := kleinAction g (p (next.symm i))
  have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have hn (k : Fin (dirichletVertices Γ o F).card) : ‖p k‖ ≤ 1 :=
    dirichletVertices_norm_le_one Γ hf o F hD _ (dirichletVertexEnumeration Γ o F hD k).2
  have hbase : kleinAction g (p i) = Complex.I := by
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹)
      (orderedDirichletVertex Γ o F hD i) = Complex.I
    rw [hPole, map_inv, kleinAction_inv_closedDisk _ hI]
  have hna : ‖a‖ ≤ 1 := by
    have hh := kleinAction_maps_closedDisk g (by simpa using hn (next i))
    simpa using hh
  have hnb : ‖b‖ ≤ 1 := by
    have hh := kleinAction_maps_closedDisk g (by simpa using hn (next.symm i))
    simpa using hh
  have haI : a ≠ Complex.I := by
    intro he
    have hh := kleinAction_injOn_closedDisk g (by simpa using hn (next i))
      (by simpa using hn i) (he.trans hbase.symm)
    exact orderedDirichletVertex_adjacent_ne Γ hf o F hD i hh.symm
  have hbI : b ≠ Complex.I := by
    intro he
    have hh := kleinAction_injOn_closedDisk g (by simpa using hn (next.symm i))
      (by simpa using hn i) (he.trans hbase.symm)
    exact (actual_vertex_neighbor_indices_distinct Γ hf o F hD i).1
      (orderedDirichletVertex_injective Γ o F hD hh)
  have ha : a.im < 1 := im_lt_one_of_closed_disk_ne_I a hna haI
  have hb : b.im < 1 := im_lt_one_of_closed_disk_ne_I b hnb hbI
  have hd : g.val.det = 1 := by simp [g]
  have hab : 0 < cross (a - Complex.I) (b - Complex.I) := by
    have hh := (kleinAction_orient_sign_closed g (p i) (p (next i)) (p (next.symm i))
      (hn _) (hn _) (hn _)).1.mpr (by
        simpa only [hd, one_pow, one_mul] using
          (show 0 < orient (p i) (p (next i)) (p (next.symm i)) from
            actual_corner_cross_pos Γ hf o F hD i))
    change 0 < cross (a-kleinAction g (p i)) (b-kleinAction g (p i)) at hh
    rwa [hbase] at hh
  refine ⟨idealVerticalCoordinate_lt a b ha hb hab, ?_⟩
  obtain ⟨ε, hε, hgerm⟩ := exists_full_polyhedron_corner_radius Γ hf o F hD i
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_kleinAction_closedDisk (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I hI) ε hε
  obtain ⟨Y, hY, hheight⟩ := exists_height_klein_near_I δ hδ
  refine ⟨Y, hY, ?_⟩
  intro z hz
  have hzB := hheight (P⁻¹ • z) hz
  have himage : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) (klein (P⁻¹ • z)) =
      klein z := by
    rw [kleinAction_klein]
    change klein (P • (P⁻¹ • z)) = klein z
    rw [smul_inv_smul]
  have hnear : klein z ∈ ball (p i) ε := by
    have hh := hsmall (by simpa using (klein_norm_lt_one (P⁻¹ • z)).le) hzB
    rw [himage, ← hPole] at hh
    exact hh
  have hDC : z ∈ dirichletCell Γ o ↔ klein z ∈ fullKleinPolyhedron Γ o F := by
    rw [hD]
    constructor
    · intro h a ha
      exact (dist_le_iff_klein_halfplane o (a • o) z).mp (h a ha)
    · intro h a ha
      exact (dist_le_iff_klein_halfplane o (a • o) z).mpr (h a ha)
  have hcone : klein z ∈ fullKleinPolyhedron Γ o F ↔
      klein z ∈ dirichletVertexCone Γ o F hD i := by
    have hh := congrArg (fun s : Set ℂ => klein z ∈ s) hgerm
    have hnear' : klein z ∈ ball (orderedDirichletVertex Γ o F hD i) ε := hnear
    simp only [mem_inter_iff, hnear', and_true] at hh
    exact Iff.of_eq hh
  have htrans := slKleinAction_cone_iff_closed P⁻¹ (p i) (p (next i)) (p (next.symm i))
    (klein z) (hn _) (hn _) (hn _) (klein_norm_lt_one z).le (actual_corner_cross_pos Γ hf o F hD i)
  rw [hbase, kleinAction_klein] at htrans
  have hC : klein z ∈ dirichletVertexCone Γ o F hD i ↔
      klein (P⁻¹ • z)-Complex.I ∈ positiveCone (a - Complex.I) (b - Complex.I) := by
    change klein z-p i ∈ positiveCone (p (next.symm i)-p i) (p (next i)-p i) ↔ _
    rw [positiveCone_comm]
    exact htrans.symm
  exact hDC.trans (hcone.trans (hC.trans (ideal_cone_iff_vertical_strip a b ha hb hab (P⁻¹ • z))))

/-- A same-object primitive cusp, full boundary stabilizer, actual high strip and actual
cycle-word power are simultaneously produced for every original ideal vertex. The integer
power may be zero: nontrivial ideal holonomy and ideal ν-exhaustion remain open. -/
theorem exists_actual_ideal_vertex_cusp_holonomy_strip (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (hi : ‖orderedDirichletVertex Γ o F hD i‖ = 1) :
    ∃ γ ∈ finiteMeetingPrimitiveLifts Γ hf o ho, ∃ (P : SL(2, ℝ)) (q : ℝ), q ≠ 0 ∧
      (inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) ∧
      orderedDirichletVertex Γ o F hD i =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I ∧
      (∀ a : Γ, kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ)))
          (orderedDirichletVertex Γ o F hD i) = orderedDirichletVertex Γ o F hD i ↔
        ∃ n : ℤ, a = γ ^ n) ∧
      (idealCornerLeft Γ o F hD i P < idealCornerRight Γ o F hD i P ∧
        ∃ Y : ℝ, 0 < Y ∧ ∀ z : ℍ, Y < (P⁻¹ • z).im →
          (z ∈ dirichletCell Γ o ↔ idealCornerLeft Γ o F hD i P ≤ (P⁻¹ • z).re ∧
            (P⁻¹ • z).re ≤ idealCornerRight Γ o F hD i P)) ∧
      ∃ n : ℤ, actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i) = γ ^ n := by
  obtain ⟨γ, hγF, P, q, hq, hform, hpole⟩ := exists_actual_ideal_vertex_cusp Γ hf o ho F hD i hi
  have hγ := ((mem_finiteMeetingPrimitiveLifts Γ hf o ho γ).mp hγF).1
  have hstab : ∀ a : Γ, kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ)))
      (orderedDirichletVertex Γ o F hD i) = orderedDirichletVertex Γ o F hD i ↔
      ∃ n : ℤ, a = γ ^ n := by
    intro a
    rw [hpole]
    exact cusp_boundary_stabilizer_iff Γ γ hγ P q hq hform a
  exact ⟨γ, hγF, P, q, hq, hform, hpole, hstab,
    exists_ideal_corner_high_strip Γ hf o F hD i P hpole,
    (hstab _).mp (actualVertexCycle_word_fixes_vertex Γ hf o F hD i)⟩

end WP.Geometry.HyperbolicDirichlet
