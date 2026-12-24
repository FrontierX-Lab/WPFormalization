import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPullback

/-! Pull back a line and its actual connection using locally compatible transition functions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff

variable {I J A B E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : OpenSmoothChartArrows I A E} {D : OpenSmoothChartArrows J B F}

namespace LocalMap

variable (L : LocalMap C D) (M : OpenComplexLineFrames D)

open Classical in
def transition (a : A) (x : E) : ℂ :=
  if h : x ∈ C.overlap a then M.changeFrame (L.onArrow a ⟨x,h⟩) (L.onChart (C.source a) x)
  else 0

theorem transition_at (a : A) {x : E} (hx : x ∈ C.overlap a) :
    L.transition M a x = M.changeFrame (L.onArrow a ⟨x,hx⟩) (L.onChart (C.source a) x) := by
  rw [transition,dite_eq_left hx]

def Matches : Prop :=
  ∀ a (x : C.overlap a), L.transition M a =ᶠ[𝓝 x.val]
    (L.forget.pullbackLineFrames M).changeFrame ⟨a,x⟩

variable {L M}

def Matches.line (h : L.Matches M) : OpenComplexLineFrames C where
  changeFrame := L.transition M
  smooth a x hx := by
    let b : Branch C := ⟨a,⟨x,hx⟩⟩
    have hs := ((L.forget.pullbackLineFrames M).smooth b).contDiffAt
      ((L.refined.overlapOpen b).mem_nhds (L.full _ _))
    exact (hs.congr_of_eventuallyEq (h a ⟨x,hx⟩)).contDiffWithinAt
  nonzero a x hx := by
    rw [L.transition_at M a hx]
    exact (L.forget.pullbackLineFrames M).nonzero ⟨a,⟨x,hx⟩⟩ x (L.full _ _)

def Matches.connection (h : L.Matches M) (c : OpenComplexLineConnection D M) :
    OpenComplexLineConnection C h.line where
  localForm := (L.forget.pullbackLineConnection c).localForm
  smooth := (L.forget.pullbackLineConnection c).smooth
  changeLocal a x hx := by
    let b : Branch C := ⟨a,⟨x,hx⟩⟩
    have hg : complexLineGaugeForm (h.line.changeFrame a) x =
        complexLineGaugeForm ((L.forget.pullbackLineFrames M).changeFrame b) x := by
      have e : h.line.changeFrame a =ᶠ[𝓝 x] (L.forget.pullbackLineFrames M).changeFrame b :=
        h a ⟨x,hx⟩
      unfold complexLineGaugeForm
      rw [e.fderiv_eq (𝕜 := ℝ),e.self_of_nhds]
    rw [hg]
    exact (L.forget.pullbackLineConnection c).changeLocal b x (L.full _ _)

theorem Matches.quotient (h : L.Matches M) (c : OpenComplexLineConnection D M) :
    L.restrict.pullbackQuotient 2 (h.connection c).firstChernQuotient =
      L.forget.pullbackQuotient 2 c.firstChernQuotient := by
  rw [L.forget.firstChernQuotient_pullback]
  change L.restrict.pullbackQuotient 2 ((C.exactForms 2).mkQ
    ⟨(h.connection c).curvature,(h.connection c).differential_curvature⟩) =
    (L.refined.exactForms 2).mkQ ⟨(L.forget.pullbackLineConnection c).curvature,
      (L.forget.pullbackLineConnection c).differential_curvature⟩
  rw [L.restrict.pullbackQuotient_mk]
  apply congrArg (L.refined.exactForms 2).mkQ
  apply Subtype.ext
  exact Subtype.ext (L.restrict_val (h.connection c).curvature)

end LocalMap

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
