import Papers.WP.Proof.Geometry.ActualContactEdgeDeformation
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeReturningSpine

/-! The two moving vertices and the three indexed edge paths of an actual
contact spine determine the quantitative deformation of its true frontier. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ENNReal NNReal

namespace WP.V5.Stage1.LeafNeighborhood

open WP.External.HyperbolicPacking WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration

universe u v

/-- The true frontier length is controlled by the final three edge
length bounds when their original physical endpoints move together. -/
theorem RecordedThreeEdges.frontier_length_le_moving_vertices
    (B : BorderedGeometry.{u, v}) (N : EmbeddedNetwork.{u, 0} B.surface.Point)
    (D : NeighborhoodData N) (CY : WP.External.FiniteCyclicIntervalGeometry.Classics)
    (hc : B.surface.domain = univ) (L : LoopStraighteningClassics B hc)
    {start finish : Fin 3 → ℝ} {curve : Fin 3 → ℝ → B.surface.Point}
    (G : RecordedThreeEdges N start finish curve)
    (left right : Fin 3 → Fin 2)
    (p : Fin 3 → C(ℝ × unitInterval, B.surface.Point))
    (q : Fin 2 → C(unitInterval, B.surface.Point))
    (hVertices : Function.Injective (fun j => q j 0))
    (hStart : ∀ e t, p e (t, 0) = curve e t)
    (hLeft : ∀ e s, p e (start e, s) = q (left e) s)
    (hRight : ∀ e s, p e (finish e, s) = q (right e) s)
    (k : Fin 3 → ℝ≥0) (hLip : ∀ e, LipschitzWith (k e) (fun t => p e (t, 1))) :
    (∑ b ∈ essentialGeodesics B N D CY hc L, B.curves.length b) ≤
      2 * ∑ e, (k e : ℝ) * (finish e - start e) := by
  have hCurve (j : N.Edge) : N.curve j = curve (G.index.symm j) := by
    have h := congrFun G.curve_eq (G.index.symm j)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h
  have hS (j : N.Edge) : N.start j = start (G.index.symm j) := by
    have h := congrFun G.start_eq (G.index.symm j)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h
  have hF (j : N.Edge) : N.finish j = finish (G.index.symm j) := by
    have h := congrFun G.finish_eq (G.index.symm j)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h
  let sourceLabel (d : NetworkDart N) : Fin 2 :=
    if d.2 then right (G.index.symm d.1) else left (G.index.symm d.1)
  let targetLabel (d : NetworkDart N) : Fin 2 :=
    if d.2 then left (G.index.symm d.1) else right (G.index.symm d.1)
  have hSource (d : NetworkDart N) (s : unitInterval) :
      p (G.index.symm d.1) (dartParameter N d 0, s) = q (sourceLabel d) s := by
    obtain ⟨i,b⟩ := d
    cases b
    · change p (G.index.symm i) ((1-(0 : ℝ))*N.start i + 0*N.finish i, s) =
        q (left (G.index.symm i)) s
      simp only [sub_zero,one_mul,zero_mul,add_zero,hS,hLeft]
    · change p (G.index.symm i) ((1-(0 : ℝ))*N.finish i + 0*N.start i, s) =
        q (right (G.index.symm i)) s
      simp only [sub_zero,one_mul,zero_mul,add_zero,hF,hRight]
  have hTarget (d : NetworkDart N) (s : unitInterval) :
      p (G.index.symm d.1) (dartParameter N d 1, s) = q (targetLabel d) s := by
    obtain ⟨i,b⟩ := d
    cases b
    · change p (G.index.symm i) ((1-(1 : ℝ))*N.start i + 1*N.finish i, s) =
        q (right (G.index.symm i)) s
      simp only [sub_self,one_mul,zero_mul,zero_add,hF,hRight]
    · change p (G.index.symm i) ((1-(1 : ℝ))*N.finish i + 1*N.start i, s) =
        q (left (G.index.symm i)) s
      simp only [sub_self,one_mul,zero_mul,zero_add,hS,hLeft]
  let p' (e : N.Edge) := p (G.index.symm e)
  let k' (e : N.Edge) := k (G.index.symm e)
  have hStart' (e : N.Edge) (t : ℝ) : p' e (t, 0) = N.curve e t := by
    rw [hCurve]
    exact hStart _ _
  have hJoint (d e : NetworkDart N) (he : dartFinish N d = dartStart N e) (s : unitInterval) :
      p' d.1 (dartParameter N d 1, s) = p' e.1 (dartParameter N e 0, s) := by
    have hLabel : targetLabel d = sourceLabel e := by
      apply hVertices
      calc
        q (targetLabel d) 0 = p' d.1 (dartParameter N d 1, 0) := (hTarget d 0).symm
        _ = dartFinish N d := (hStart' _ _).trans (dartPoint_one N d)
        _ = dartStart N e := he
        _ = p' e.1 (dartParameter N e 0, 0) :=
          ((hStart' _ _).trans (dartPoint_zero N e)).symm
        _ = q (sourceLabel e) 0 := hSource e 0
    exact (hTarget d s).trans ((congrArg (fun j => q j s) hLabel).trans (hSource e s).symm)
  apply (essentialGeodesics_length_le_deformed_edges B N D CY hc L p' hStart' hJoint k'
    (fun j => hLip (G.index.symm j))).trans_eq
  congr 1
  calc
    _ = ∑ e, (k (G.index.symm e) : ℝ) *
        (finish (G.index.symm e) - start (G.index.symm e)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hS,hF]
    _ = ∑ e, (k e : ℝ) * (finish e - start e) :=
      G.index.symm.sum_comp (fun i => (k i : ℝ) * (finish i - start i))

end WP.V5.Stage1.LeafNeighborhood
