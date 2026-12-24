import Papers.WP.Proof.External.IntrinsicCompletionClassicalTarget
import Papers.WP.Proof.Geometry.ActualIntrinsicCompletion.Completion

/-! ONE exact Root-approved ordinary intrinsic-length completion composition.
Martelli2013 printed52--54/80--81 and uniqueness of metric completion.
Approval: _out/v5-stage1/reviews/short-intrinsic-completion/approval.json.
The metric on the common open image is its intrinsic path-length metric,
NOT the ambient restricted metric. Every formal boundary germ is retained.
No pants, numeric tag, recording, WP, expectation or rate is an output. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.Geometry.Classical

set_option warningAsError false in
/-- The original intrinsic completion statement, including both actual
region and boundary companions. The dense common open image has the
original path metric and its complete extension retains the formal boundary. -/
theorem same_image_intrinsic_completion :
    WP.V5.Proposals.IntrinsicCompletion.GenericSameImageCompletionTarget.{u,v} := by
  intro B hC P Q _hPRegion _hPBoundary _hQRegion _hQBoundary hNonempty hImage
  exact WP.V5.Stage1.IntrinsicCompletion.same_actual_open_image_completion hC P Q hNonempty hImage

end WP.Geometry.Classical
