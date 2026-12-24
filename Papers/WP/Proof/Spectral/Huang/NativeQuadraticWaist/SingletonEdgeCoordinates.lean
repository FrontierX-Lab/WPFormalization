import Papers.WP.Proof.Spectral.Huang.QuadraticCarrier.SingletonCarrierPattern
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section
namespace WP.V5.Spectral.NativeQuadraticWaistProof
open WP WP.V5.Spectral WP.V5.Spectral.QuadraticCarrierProof MeasureTheory

/-- The unique actual edge is the edge of the literal boundary slot0. -/
@[instance_reducible] def singletonEdgeUnique (p:CarrierPattern 1) : Unique p.Edge where
  default := p.edgeOfSlot 0
  uniq e := by
    cases e with
    | inl A =>
      have hc:=p.pairs_card A.property
      have hb:=Finset.card_le_univ A.val
      simp only [Fintype.card_fin] at hb
      exact False.elim (by omega)
    | inr i =>
      have he:=p.edgeOfSlot_unpaired i
      rw [←he,Fin.eq_zero i.val]

/-- True physical Lebesgue coordinate change on the SAME native edge space.
The generic product-measure theorem supplies the measure preservation. -/
theorem singleton_edge_integral (p:CarrierPattern 1)(F:(p.Edge→ℝ)→ℝ) :
    (∫y,F y)=(∫s:ℝ,F (fun _=>s)) := by
  let _ : Unique p.Edge := singletonEdgeUnique p
  let e: (p.Edge→ℝ)≃ᵐℝ := MeasurableEquiv.funUnique p.Edge ℝ
  have h:MeasurePreserving e volume volume := by
    convert volume_preserving_funUnique p.Edge ℝ using 1
    congr 1
    exact congrArg
      (fun ft:Fintype p.Edge=>@MeasureSpace.pi p.Edge ft (fun _=>ℝ) (fun _=>Real.measureSpace))
      (Subsingleton.elim _ _)
  have hi := (h.symm e).integral_comp' F
  exact hi.symm

end WP.V5.Spectral.NativeQuadraticWaistProof
