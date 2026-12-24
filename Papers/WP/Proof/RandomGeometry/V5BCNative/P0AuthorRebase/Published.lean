import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.GraftFinish
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.MarkedPartial

/-! Direct construction of the approved modified-root recipe.
Budd--Curien arXiv2508.18792v1 Def15/18, Eq37/39 and Prop21, full pp46--48,
50--52: the modified Kesten ancestor rooted at the real red root, literal
K*q^K actual red-incoming angular cells, all K black children, one uniform
whole infinite pi/2 child, ordinary finite pi/2 others, actual Code support.
Root approval4a336950add0bac48cf80bac55d62e3bd2f2e7e1bea7dbd53c2d30cecd9b7e74
licenses exactly the frozen author target2eb5065c..., not the native rootPatch
reindex or any current-paper growing-prefix/Palm/area/q result. Those are not
fields or conclusions of this prior input. -/
noncomputable section
namespace WP.V5.Brownian.BC.P0AuthorRebase.Classical
open Common SourceTail FixedCutProduct P0RootProposal

/-- The joint law is obtained by marking a red cell and grafting the actual
finite subtrees and one whole infinite trajectory. -/
theorem published_author_root_factorization (S0 : ClassicalSpineSource rootType)
    (S : ClassicalSpineSource halfType) : PriorAuthorRootFactorization S0 S := by
  exact prior_of_marked_le S0 S (marked_bound S)

end WP.V5.Brownian.BC.P0AuthorRebase.Classical
