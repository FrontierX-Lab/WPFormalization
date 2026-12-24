import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.CutDefinitions
import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCPrefixCellFactorization

noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem packed_components (l r : Shape) (ab : ℝ × ℝ) (x : Coordinates l) (y : Coordinates r) :
    (firstAngles l r ((WP.V5.BC.splitBranch l r).symm (ab,x,y)),
      leftCoordinates l r ((WP.V5.BC.splitBranch l r).symm (ab,x,y)),
      rightCoordinates l r ((WP.V5.BC.splitBranch l r).symm (ab,x,y))) = (ab,x,y) :=
  (WP.V5.BC.splitBranch_apply l r _).symm.trans ((WP.V5.BC.splitBranch l r).apply_symm_apply (ab,x,y))

theorem packed_first (l r : Shape) (ab : ℝ × ℝ) (x : Coordinates l) (y : Coordinates r) :
    firstAngles l r ((WP.V5.BC.splitBranch l r).symm (ab,x,y)) = ab :=
  congrArg Prod.fst (packed_components l r ab x y)

theorem packed_left (l r : Shape) (ab : ℝ × ℝ) (x : Coordinates l) (y : Coordinates r) :
    leftCoordinates l r ((WP.V5.BC.splitBranch l r).symm (ab,x,y)) = x :=
  congrArg (fun q => q.2.1) (packed_components l r ab x y)

theorem packed_right (l r : Shape) (ab : ℝ × ℝ) (x : Coordinates l) (y : Coordinates r) :
    rightCoordinates l r ((WP.V5.BC.splitBranch l r).symm (ab,x,y)) = y :=
  congrArg (fun q => q.2.2) (packed_components l r ab x y)

end WP.V5.Brownian.BC.CyclicReroot
