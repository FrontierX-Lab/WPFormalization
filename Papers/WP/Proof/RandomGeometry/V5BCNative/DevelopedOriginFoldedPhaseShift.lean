import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginMarkedFoldedVisits
import Mathlib.Algebra.Order.Interval.Set.Monoid

/-! The genuine ideal abscissa of one folded corner has a well-defined
phase independently of its chosen marked original root lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- Changing the outgoing root lift of one original folded ray by the
unit cusp period translates its actual ideal abscissa by the same integer. -/
theorem actual_finite_folded_marked_root_phase_congruent (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (i : Fin (t.val.1.numLeaves+1)) (w : Vertex (.inl t.val)) (k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) (R.leafLabels i).val 0 w k ∨
      AdjacentSides (.inl t.val) w k (R.leafLabels i).val 0)
    (ab : ℝ × ℝ) (hw : vertexAngles (.inl t.val) w = some ab)
    (d δ ε : R.cusps.lift.group) (y : ℍ)
    (hy : finiteOriginKleinDualCenter t R (w,d) = klein y) :
    let P := finiteOriginUnitFrame t R
    let v := (R.leafLabels i).val
    let G := finiteOriginKleinTileCorner t R (v,d)
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    let a (A : SL(2,ℝ)) := let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) (G 2)
      q.re/(1-q.im)
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G 0) = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G 0) = Complex.I →
    ∃ n : ℤ, a S = (n:ℝ)+a T := by
  intro P v G S T a hS hT
  let H := finiteOriginKleinTileCorner t R (w,d)
  let E := klein ⁻¹' segment ℝ (klein y) (G 2)
  have hG : G 0 = H (k+1) := by
    rcases hSide with h | h
    · exact (actual_finite_klein_seam_corners R.geometry.atlas v w 0 k h
        (finiteOriginKleinChart t R v) (finiteOriginKleinChart t R w) (d:SL(2,ℝ))
        (finiteOriginKleinChart_mk t R v) (finiteOriginKleinChart_mk t R w)).1
    · exact (actual_finite_klein_seam_corners R.geometry.atlas w v k 0 h
        (finiteOriginKleinChart t R w) (finiteOriginKleinChart t R v) (d:SL(2,ℝ))
        (finiteOriginKleinChart_mk t R w) (finiteOriginKleinChart_mk t R v)).2.1.symm
  have hHs : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (H (k+1)) = Complex.I :=
    (congrArg _ hG.symm).trans hS
  have hHt : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (H (k+1)) = Complex.I :=
    (congrArg _ hG.symm).trans hT
  obtain ⟨_,_,_,_,hSlt,_,_,hSim,_⟩ :=
    actual_finite_folded_marked_root_visit_intervals t R hN i w k hSide ab hw d δ y hy hHs
  obtain ⟨_,_,_,_,hTlt,_,_,hTim,_⟩ :=
    actual_finite_folded_marked_root_visit_intervals t R hN i w k hSide ab hw d ε y hy hHt
  obtain ⟨n,hn⟩ := actual_finite_root_lifts_same_corner_differ_by_period t R δ ε
    (G 0) (finiteOriginKleinTileCorner_norm t R (v,d) 0) hS hT
  refine ⟨n,?_⟩
  have hTrans : (fun z : ℍ => (S • z).re) = (fun u : ℝ => (n:ℝ)+u) ∘ (fun z : ℍ => (T • z).re) := by
    funext z
    change (S • z).re = (n:ℝ)+(T • z).re
    rw [hn z,UpperHalfPlane.vadd_re]
  have hImage : Ico (S • y).re (a S) = Ico ((n:ℝ)+(T • y).re) ((n:ℝ)+a T) := by
    calc
      _ = (fun z : ℍ => (S • z).re) '' E := hSim.symm
      _ = (fun u : ℝ => (n:ℝ)+u) '' Ico (T • y).re (a T) := by
        rw [hTrans]
        have h := congrArg (fun U : Set ℝ => (fun u : ℝ => (n:ℝ)+u) '' U)
          (show (fun z : ℍ => (T • z).re) '' E = Ico (T • y).re (a T) from hTim)
        change ((fun z : ℍ => (n:ℝ)+(T • z).re) '' E) = _
        simpa only [image_image] using h
      _ = _ := image_const_add_Ico _ _ _
  change (S • y).re < a S at hSlt
  change (T • y).re < a T at hTlt
  have hTlt' : (n:ℝ)+(T • y).re < (n:ℝ)+a T := by linarith only [hTlt]
  have hSup := congrArg (fun u : Set ℝ => sSup u) hImage
  rwa [csSup_Ico hSlt,csSup_Ico hTlt'] at hSup

end WP.V5.Brownian.BC
