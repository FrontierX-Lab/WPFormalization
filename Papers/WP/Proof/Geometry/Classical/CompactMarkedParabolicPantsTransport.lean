import Papers.WP.Proof.Geometry.MarkedParabolicPants.ActualCompactMarkedTransport

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.MarkedPantsTransportClassical

/-- The exact explicitly C∞ compact relative marked-pants composition approved
separately from Goldman, Catanese and Borthwick--Judge--Perry. The six smoothness
orders are C∞, not analytic omega. No paper trial or spectral result occurs. -/
theorem compact_marked_parabolic_pants_transport :
    WP.V5.Stage1.MarkedPantsFamilyProposal.CompactMarkedParabolicPantsTransport := by
  exact WP.V5.Stage1.MarkedPantsFamilyProposal.actual_compact_marked_transport

end WP.V5.Stage1.MarkedPantsTransportClassical

#print axioms WP.V5.Stage1.MarkedPantsTransportClassical.compact_marked_parabolic_pants_transport
