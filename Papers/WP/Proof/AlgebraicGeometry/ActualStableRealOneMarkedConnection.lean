import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedMetric

/-! The normalized metric descends along each marked curve isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open ComplexEtale ComplexEtale.Pieces WeierstrassProjective WP.Geometry.FubiniStudy


instance normalizedGroundFinite (b : Bool) : LocallyOfFiniteType (normalized b).ground :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℂ (Polynomial ℂ)))

def Scaling (f : Frame) : Prop :=
  ∀ {i j : Index normalized} {x y : Model 1}
    (a : (fullPieces f).curve i x ⟶ (fullPieces f).curve j y),
    let u := scalarOf (P := fullPieces f) a 0
    u ^ 4 * (if i.1 then 1 else x 0) = (if j.1 then 1 else y 0) ∧
    u ^ 6 * (if i.1 then x 0 else 1) = (if j.1 then y 0 else 1)

variable {f : Frame} (R : (fullPieces f).Pairs) (h : Scaling f)

def powerMetric : Hermitian.Metric (line R 0) where
  normSq i := chartMetric i.1
  positive _ _ _ := powerMetric_pos _ _
  smooth i := ((powerMetric_smooth (if i.1 then 2 else 3)).comp
    (contDiff_apply ℝ ℂ (0 : Fin 1))).contDiffOn
  compatible b x hx := by
    have hl := b.branch.left x hx
    have hr := b.branch.right x hx
    have h₁ := b.branch.source hx
    have h₂ := b.branch.target (b.branch.change.map_source hx)
    obtain ⟨e, he⟩ := exists_iso_of_point h₁ h₂ hl hr
    have hc : (line R 0).changeFrame b x = scalarOf (P := fullPieces f) e 0 :=
      ((Pieces.marked R).changeFrame_eq 0 (Pieces.frames R 0) b hx).trans
        (factor_point h₁ h₂ e he 0)
    have hn := (line R 0).nonzero b x hx
    rw [hc] at hn ⊢
    exact chartMetric_scale x _ _ hn (h e).1 (h e).2

def powerConnection : OpenComplexLineConnection (realDiagram R)
    ((realMarked R).line 0 (realFrames R 0)) :=
  chern R 0 (powerMetric R h)

def powerConnections : AtlasUnion.Connections R :=
  Fin.cases (powerConnection R h) (fun i => Fin.elim0 i)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
