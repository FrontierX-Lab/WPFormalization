import Papers.WP.Proof.Local.DoublyPointedSurface.MarkedBallApproximation

/-! Original forward Borel evaluation for physically measured doubly
pointed quotients, with a unit mass at the actual second point. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Local.MarkedQuotientMTP.Classical
open WP.V5.Local.DoubleSurface

theorem actual_joint_marked_class_borel : JointMarkedClassBorelTarget :=
  measurable_markedClass_proved

end WP.V5.Local.MarkedQuotientMTP.Classical
