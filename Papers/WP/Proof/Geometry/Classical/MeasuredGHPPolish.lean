import Papers.WP.Proof.Geometry.MeasuredGHPPolish.ProperCompletion

/-! ONE precisely Root-approved external target: ADH, EJP18(2013),paper14,
Theorem2.5(ii),p5; Definition2.7 and Theorem2.9(ii),p6. Local Polishness is ONLY
on the actual approximate-midpoint/length subspace. No full proper/GP claim.
Exact approval SHA2da26ba7c58953957b953b6ef393007b99ff8e0de68a687a39b5a6f48c88c39c. -/
noncomputable section
namespace WP.V5.MeasuredGeometry.ClassicalProposal

def ADHPolishTarget : Prop :=
  PolishSpace CompactGHP ∧ PolishSpace ProperLengthGHP

end WP.V5.MeasuredGeometry.ClassicalProposal
namespace WP.V5.MeasuredGeometry.Classical

theorem measured_ghp_polish : ClassicalProposal.ADHPolishTarget := by
  exact ⟨PolishConstruction.compactGHP_polish, PolishConstruction.properLengthGHP_polish⟩

end WP.V5.MeasuredGeometry.Classical
