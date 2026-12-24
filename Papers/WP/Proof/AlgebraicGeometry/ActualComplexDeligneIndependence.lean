import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneHermitian
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFrameGauge

/-! Independence of the first Chern class under changes of all three logarithmic frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

open WP.AlgebraicGeometry.MarkedCurves.Deligne

variable (R : P.Pairs) (k t : DetFrames P)

def detGauge (i : Index Y) : Γ((P.family i).base, ⊤)ˣ :=
  (t i).coefficient (k i) (Iso.refl _)

theorem detGauge_point {i j : Index Y} {x y : Model d}
    (a : P.curve i x ⟶ P.curve j y) :
    detScalar a k *
      complexPointEval ((P i).coordinates.point x) (detGauge k t i).val =
    detScalar a t *
      complexPointEval ((P j).coordinates.point y) (detGauge k t j).val := by
  let _ := (P i).affine
  let _ := (P j).affine
  unfold detGauge detScalar
  rw [read_identity, read_identity]
  exact Triple.gauge _ _ _ _ _

variable [∀ i, LocallyOfFiniteType (Y i).ground]

def detFrameIso : OpenComplexLineFrameIso (detReal R k) (detReal R t) where
  scalar i := complexRegularValue ((realMarked R).chart i).point (detGauge k t i).val
  smooth i := ((realMarked R).chart i).regular _
  nonzero i _ hx := ((realMarked R).chart i).unit_ne_zero (detGauge k t i) hx
  compatible b z hz := by
    rw [complexRegularValue_on _ _ ((realDiagram R).overlapSub b hz),
      complexRegularValue_on _ _ ((realDiagram R).mapsTo b hz)]
    let x := complexify d z
    change detFactor R k b.i b.j (b.branch.point x) *
        complexPointEval ((P b.i).coordinates.point x) (detGauge k t b.i).val =
      detFactor R t b.i b.j (b.branch.point x) *
        complexPointEval ((P b.j).coordinates.point
          (complexify d ((complexify d).symm (b.branch.change x)))) (detGauge k t b.j).val
    have hx : x ∈ b.branch.change.source := hz
    have h₁ := b.branch.source hx
    have h₂ := b.branch.target (b.branch.change.map_source hx)
    obtain ⟨a,ha⟩ := exists_iso_of_point h₁ h₂ (b.branch.left x hx) (b.branch.right x hx)
    rw [(complexify d).apply_symm_apply, detFactor_point h₁ h₂ a k ha,
      detFactor_point h₁ h₂ a t ha]
    exact detGauge_point k t a

theorem determinant_independent
    (D : OpenComplexLineConnection (realDiagram R) (detReal R k))
    (E : OpenComplexLineConnection (realDiagram R) (detReal R t)) :
    D.firstChernQuotient = E.firstChernQuotient :=
  (detFrameIso R k t).firstChernQuotient_eq D E

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
