import Papers.WP.Proof.Geometry.ActualNativeFaces.TotalAreaBound
import Papers.WP.Proof.External.NonsimpleAreaContainerDefinitions

/-! ONE independently approved ordinary auxiliary-container input.
Hide arXiv:2107.14555v4 Def4.10/Lemma4.11(3),printed22; exact generic
normal intrinsic completion/catalogue/doubling/region dictionary is part of
this deferred composition. No canonical support or paper budget/statistic
is a source output. Approval: root-source-review/small-area-container.md. -/
noncomputable section
universe u v
namespace WP.V5.Stage1.NonsimpleArea.Classical

set_option warningAsError false in
/-- Any complete actual finite-area source and original nonsimple primitive
have an auxiliary normal geodesic region of area at most four times its
original physical length. This is the exact approved Target, not the own
canonical supporting region or its area inequality. -/
theorem small_area_container : SmallAreaContainerTarget.{u,v} := by
  exact WP.V5.Stage1.NonsimpleArea.smallAreaContainer_proved

end WP.V5.Stage1.NonsimpleArea.Classical
