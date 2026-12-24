import Papers.WP.Proof.Geometry.ActualIdealCornerStrips
import Papers.WP.Proof.Geometry.CompactConvexIncidentAngleTotals

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.FiniteHalfspaces WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.EuclideanConvexFan WP.Geometry.CornerCones WP.Geometry.CircularSectors

variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f)) (c : ℂ) (hc : c ∈ interior (affineRegion f))
variable (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)

/-- Ideal indices refer to genuine distinct extreme vertices, not support labels. -/
abbrev MixedIdealIndex := {i : Fin (affineVertices f).card //
  ‖orderedAffineVertex f c hc i‖ = 1}

def mixedIdealLeft (i : Fin (affineVertices f).card) (P : SL(2, ℝ)) : ℝ :=
  idealVerticalCoordinate (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹)
    (orderedAffineVertex f c hc (finRotate (affineVertices f).card i)))

def mixedIdealRight (i : Fin (affineVertices f).card) (P : SL(2, ℝ)) : ℝ :=
  idealVerticalCoordinate (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹)
    (orderedAffineVertex f c hc ((finRotate (affineVertices f).card).symm i)))

include hcompact hsub in
/-- A real high strip follows from this actual polygon's two-neighbor cone germ.
No orbit-area, complete Dirichlet polygon or preexisting cusp chart is assumed. -/
theorem exists_mixed_ideal_corner_high_strip (i : Fin (affineVertices f).card)
    (P : SL(2, ℝ)) (hPole : orderedAffineVertex f c hc i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) :
    mixedIdealLeft f c hc i P < mixedIdealRight f c hc i P ∧
      ∃ Y : ℝ, 0 < Y ∧ ∀ z : ℍ, Y < (P⁻¹ • z).im →
        (klein z ∈ affineRegion f ↔
          mixedIdealLeft f c hc i P ≤ (P⁻¹ • z).re ∧
            (P⁻¹ • z).re ≤ mixedIdealRight f c hc i P) := by
  let p := orderedAffineVertex f c hc
  let next := finRotate (affineVertices f).card
  let g := Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹
  let a := kleinAction g (p (next i))
  let b := kleinAction g (p (next.symm i))
  have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have hn (k : Fin (affineVertices f).card) : ‖p k‖ ≤ 1 :=
    by
      simpa only [mem_closedBall, dist_zero_right] using
        hsub (orderedAffineVertex_extreme f c hc k).1
  have hbase : kleinAction g (p i) = Complex.I := by
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹)
      (orderedAffineVertex f c hc i) = Complex.I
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
    exact orderedAffineVertex_adjacent_ne f hcompact c hc i hh.symm
  have hbI : b ≠ Complex.I := by
    intro he
    have hh := kleinAction_injOn_closedDisk g (by simpa using hn (next.symm i))
      (by simpa using hn i) (he.trans hbase.symm)
    exact (affine_neighbor_indices_distinct f hcompact c hc i).1
      (orderedAffineVertex_injective f c hc hh)
  have ha : a.im < 1 := im_lt_one_of_closed_disk_ne_I a hna haI
  have hb : b.im < 1 := im_lt_one_of_closed_disk_ne_I b hnb hbI
  have hd : g.val.det = 1 := by simp [g]
  have hab : 0 < cross (a - Complex.I) (b - Complex.I) := by
    have hh := (kleinAction_orient_sign_closed g (p i) (p (next i)) (p (next.symm i))
      (hn _) (hn _) (hn _)).1.mpr (by
        simpa only [hd, one_pow, one_mul] using
          (show 0 < orient (p i) (p (next i)) (p (next.symm i)) from
            affine_corner_cross_pos f hcompact c hc i))
    change 0 < cross (a-kleinAction g (p i)) (b-kleinAction g (p i)) at hh
    rwa [hbase] at hh
  refine ⟨idealVerticalCoordinate_lt a b ha hb hab, ?_⟩
  obtain ⟨ε, hε, hgerm⟩ := exists_affine_corner_radius f hcompact c hc i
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
  have hcone : klein z ∈ affineRegion f ↔
      klein z ∈ affineVertexCone f c hc i := by
    have hh := congrArg (fun s : Set ℂ => klein z ∈ s) hgerm
    have hnear' : klein z ∈ ball (orderedAffineVertex f c hc i) ε := hnear
    simp only [mem_inter_iff, hnear', and_true] at hh
    exact Iff.of_eq hh
  have htrans := slKleinAction_cone_iff_closed P⁻¹ (p i) (p (next i)) (p (next.symm i))
    (klein z) (hn _) (hn _) (hn _) (klein_norm_lt_one z).le (affine_corner_cross_pos f hcompact
        c hc i)
  rw [hbase, kleinAction_klein] at htrans
  have hC : klein z ∈ affineVertexCone f c hc i ↔
      klein (P⁻¹ • z)-Complex.I ∈ positiveCone (a - Complex.I) (b - Complex.I) := by
    exact htrans.symm
  exact hcone.trans (hC.trans (ideal_cone_iff_vertical_strip a b ha hb hab (P⁻¹ • z)))

end WP.Geometry.HyperbolicModel.ConvexDomain
