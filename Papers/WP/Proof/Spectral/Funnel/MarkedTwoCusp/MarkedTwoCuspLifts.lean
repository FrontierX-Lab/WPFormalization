import Papers.WP.Proof.Local.BorderedWP.Classical.PantsTraceCoordinates
import Papers.WP.Proof.Spectral.Funnel.NativeConjugacy.PeripheralGroupAlgebra
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierObjects

/-! Own SAME-actual-source extraction from the ONE generic ordinary pants
trace theorem. The entire image group and original cusp-first lengths are fixed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.MarkedTwoCuspProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedWP.Classical
open WP.V5.Spectral WP.V5.Spectral.NativeCoreConjugacyProof
open scoped UpperHalfPlane MatrixGroups

/-- The actual represented group's whole generator closure and physical
trace normalization are DERIVED; neither is a native/model result premise. -/
theorem marked_two_cusp_lifts (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (pants : ReferencePants R P 0) (x : Fin 1→ℝ)
    (rho : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths 2 x)) :
    ∃ X Y Z : SL(2,ℝ),
      (BorderedWP.markedImage rho).val.group=(Subgroup.closure {X,Y}).map
        (QuotientGroup.mk' (Subgroup.center SL(2,ℝ))) ∧
      X*Y*Z=1 ∧ Matrix.trace X.val=2 ∧ Matrix.trace Y.val=2 ∧
      Matrix.trace Z.val=-(2*Real.cosh (x 0/2)) ∧
      ∃ r : Deck R.val,
        (QuotientGroup.mk Z : PSL2)=rho.val.hom r*rho.val.hom (P.generator 2)*(rho.val.hom r)⁻¹ ∨
        (QuotientGroup.mk Z : PSL2)=rho.val.hom r*(rho.val.hom (P.generator 2))⁻¹*(rho.val.hom r)⁻¹ := by
  obtain ⟨b,l,hgen,_,hlabels,hlifts,hprod,h0,h1,h2⟩:=
    marked_pants_boundary_trace R P pants (carrierBoundaryLengths 2 x) rho
  have hL0 : carrierBoundaryLengths 2 x (0:Fin 3)=0 := rfl
  have hL1 : carrierBoundaryLengths 2 x (1:Fin 3)=0 := rfl
  have hL2 : carrierBoundaryLengths 2 x (2:Fin 3)=x 0 := rfl
  have hX : Matrix.trace (l 0).val=2 := by simpa only [hL0,zero_div,Real.cosh_zero,mul_one] using h0
  have hY : Matrix.trace (l 1).val=2 := by simpa only [hL1,zero_div,Real.cosh_zero,mul_one] using h1
  have hZ : Matrix.trace (l 2).val=-(2*Real.cosh (x 0/2)) := by simpa only [hL2] using h2
  have hImage : (BorderedWP.markedImage rho).val.group=(Subgroup.closure {l 0,l 1}).map
      (QuotientGroup.mk' (Subgroup.center SL(2,ℝ))) :=
    range_eq_projected_closure rho.val.hom (QuotientGroup.mk' _) (b 0) (b 1) (l 0) (l 1) hgen (hlifts 0) (hlifts 1)
  refine ⟨l 0,l 1,l 2,hImage,hprod,hX,hY,hZ,?_⟩
  rcases hlabels 2 with ⟨r,hr|hr⟩
  · refine ⟨r,Or.inl ?_⟩
    rw [hlifts 2]
    simpa only [map_mul,map_inv] using congrArg rho.val.hom hr
  · refine ⟨r,Or.inr ?_⟩
    rw [hlifts 2]
    simpa only [map_mul,map_inv] using congrArg rho.val.hom hr

end WP.V5.Spectral.MarkedTwoCuspProof
