import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.MarkedTraceAssembly
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ReferenceLabelledMeridians
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ReferenceTripleAssembly

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.BorderedWP.Classical
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN

/-- The original marked representation determines the signed boundary traces
of its actual ordered peripheral generators, including all cuspidal cuffs. -/
theorem marked_pants_boundary_trace :
  ∀ (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (_ : ReferencePants R P 0) (L : Fin 3 → ℝ)
    (rho : BorderedWP.MarkedRepresentation P L),
    ∃ (b : Fin 3 → Deck R.val) (lift : Fin 3 → SL(2,ℝ)),
      Subgroup.closure {b 0,b 1}=⊤ ∧
      b 0*b 1*b 2=1 ∧
      (∀ j : Fin 3, ∃ d : Deck R.val,
        b j=d*P.generator j*d⁻¹ ∨ b j=d*(P.generator j)⁻¹*d⁻¹) ∧
      (∀ j : Fin 3, (QuotientGroup.mk (lift j) : PSL2)=rho.val.hom (b j)) ∧
      lift 0*lift 1*lift 2=1 ∧
      Matrix.trace (lift 0).val=2*Real.cosh (L 0/2) ∧
      Matrix.trace (lift 1).val=2*Real.cosh (L 1/2) ∧
      Matrix.trace (lift 2).val=-(2*Real.cosh (L 2/2)) := by
  intro R P pants L rho
  obtain ⟨E,i,j,hij,hi,hj⟩ := TraceCoordinates.reference_labelled_meridians R P pants
  obtain ⟨b,hGen,hProd,hLabel,hNon⟩ :=
    TraceCoordinates.reference_triple_from_labelled_meridians R P E i j hij hi hj
  exact TraceCoordinates.marked_trace_of_reference_peripheral_triple R P L rho b hGen hProd hLabel hNon

end WP.V5.Local.BorderedWP.Classical

#print axioms WP.V5.Local.BorderedWP.Classical.marked_pants_boundary_trace
