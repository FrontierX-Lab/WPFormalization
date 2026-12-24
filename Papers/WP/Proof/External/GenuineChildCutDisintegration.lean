import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRankZeroDisintegration
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNonemptyDisintegration

/-! ONE proof-only ordinary Stage1 input. Root's exact approval is
_out/v5-stage1/reviews/genuine-child-cut-wp/approval.json (c618d016...).
Mirzakhani Invent167(2007) Thm2.1 and §7, especially open-set measure(7.5)
and Lemma7.2 with the full-orbifold calibration Do–Norbury math/0603406v1 §1,
Wright1905.01753v2 p13 fn2 and Huang2611.01477v1 pp20–21. The proof uses
the actual empty-cut comparison and the measured physical chart for nonempty cuts. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.GenuineChildCut.Classical
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1 WP.Geometry.HyperbolicCusps

/-- The EXACT full-D generic invariant nonnegative Borel disintegration
candidate. All normal source parameters and every pointwise identification
are retained through the unchanged target definition. F is GIVEN; existence
of F and the paper's actual normalized-carrier/rooted consumers remain OWN. -/
theorem genuine_child_cut_disintegration
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (hcA : CompleteAmbient A) {g n : ℕ}
    (β : ∀ X : G.Moduli g n (fun _ => 0),
      Fin n ≃ ParabolicCuspClass (CoherentLift.chosenSourceLift (A.model g n X).surface).group)
    {r : ℕ} (D : MulticurveCutData n r) (W : ℝ) {B : SourceBundle A hcA}
    (W0 : ClassicalWPSource B) (S : ClassicalBorderedSlices W0)
    (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c)) (hg : WP.Stable g n) :
    ClassicalGenuineChildDisintegrationTarget A hcA β D W W0 S st hg := by
  cases r with
  | zero => exact classical_genuine_child_disintegration_rank_zero A hcA W0 S hg W β D st
  | succ r =>
      exact classical_genuine_child_disintegration_nonempty A hcA W0 S D st hg
        ⟨0,Nat.succ_pos r⟩ β W

end WP.V5.GenuineChildCut.Classical
