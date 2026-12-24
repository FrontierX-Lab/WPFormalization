import Papers.WP.Proof.External.HyperbolicSurfacePacking

noncomputable section
set_option autoImplicit false
universe u
open Set
open scoped UpperHalfPlane
namespace WP.V5.Stage1.DartMetric
open WP.External.HyperbolicPacking

/-- The SAME actual source axis acted on by a source deck transformation.
The physical primitive period is retained exactly. No SL preimage is used. -/
def sourceConjugateAxis (S : QuotientSurface.{u})
    (a : PrimitiveAxis S.Γ S.domain) (g : S.Γ) : PrimitiveAxis S.Γ S.domain where
  deck := g*a.deck*g⁻¹
  axis t := g.val (a.axis t)
  isometry := g.val.isometry.comp a.isometry
  period := a.period
  period_pos := a.period_pos
  translates t := by
    change g.val (a.deck.val (g.val.symm (g.val (a.axis t))))=g.val (a.axis (t+a.period))
    rw [g.val.symm_apply_apply,a.translates]
  in_domain t := S.invariant g _ (a.in_domain t)
  primitive b m hm he := by
    apply a.primitive ((MulAut.conj g).symm b) m hm
    apply (MulAut.conj g).injective
    change b^m=(MulAut.conj g) a.deck at he
    simpa only [map_pow,MulEquiv.apply_symm_apply] using he

@[simp] theorem sourceConjugateAxis_period (S : QuotientSurface.{u})
    (a : PrimitiveAxis S.Γ S.domain) (g : S.Γ) :
    (sourceConjugateAxis S a g).period=a.period := rfl

@[simp] theorem sourceConjugateAxis_axis (S : QuotientSurface.{u})
    (a : PrimitiveAxis S.Γ S.domain) (g : S.Γ) (t : ℝ) :
    (sourceConjugateAxis S a g).axis t=g.val (a.axis t) := rfl

end WP.V5.Stage1.DartMetric
