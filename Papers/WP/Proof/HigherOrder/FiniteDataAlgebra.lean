import Papers.WP.Proof.HigherOrder.FinitePowerSums
import Papers.WP.Proof.HigherOrder.DiagonalPolynomial
import Papers.WP.Proof.HigherOrder.PolynomialMomentContraction
import Papers.WP.Proof.HigherOrder.FinitePolynomialMomentAlgebra
import Papers.WP.Proof.HigherOrder.PairBoundarySplit
import Papers.WP.Proof.HigherOrder.BoundaryPolynomialHead
import Papers.WP.Proof.HigherOrder.SmallThetaData
import Papers.WP.Proof.HigherOrder.JointBoundaryHead
import Papers.WP.Proof.HigherOrder.PairEventualPolynomial
import Papers.WP.Proof.HigherOrder.JointBoundaryPair
import Papers.WP.Proof.HigherOrder.JointBoundaryCusp
import Papers.WP.Proof.HigherOrder.FiniteUnitInversion

import Papers.WP.Proof.HigherOrder.BoundaryAffineStatus
import Papers.WP.Proof.HigherOrder.BoundaryAffineMoment
import Papers.WP.Proof.HigherOrder.MultivariatePowerSums
import Papers.WP.Proof.HigherOrder.BoundarySummation
import Papers.WP.Proof.HigherOrder.JointDiagonalPolynomial
import Papers.WP.Proof.HigherOrder.JointDiagonalBoundary
import Papers.WP.Proof.HigherOrder.JointDiagonalStrata
import Papers.WP.Proof.HigherOrder.AffineShiftMoment
import Papers.WP.Proof.HigherOrder.JointShiftedKernelRecipes
import Papers.WP.Proof.HigherOrder.FiniteKernelConvolution
import Papers.WP.Proof.HigherOrder.JointSmallComponentStrata

import Papers.WP.Proof.HigherOrder.FiniteScalarFront
import Papers.WP.Proof.HigherOrder.MergerTuple
import Papers.WP.Proof.HigherOrder.LinearJointRecipes

import Papers.WP.Proof.HigherOrder.SeparatingJointKernelRecipes

import Papers.WP.Proof.HigherOrder.FiniteRatioRecipe
import Papers.WP.Proof.HigherOrder.SeparatingJointContribution

import Papers.WP.Proof.HigherOrder.BoundaryCoarsening
import Papers.WP.Proof.HigherOrder.BoundaryCoordinatePullback
import Papers.WP.Proof.HigherOrder.SelectedTuple
import Papers.WP.Proof.HigherOrder.SeparatingSeriesJointRecipe
import Papers.WP.Proof.HigherOrder.FiniteDataEnvironment

import Papers.WP.Proof.HigherOrder.CurrentGenusScalarRecipe

import Papers.WP.Proof.HigherOrder.PathPivotProjection
import Papers.WP.Proof.HigherOrder.FirstAdjacentJointRecipe
import Papers.WP.Proof.HigherOrder.ProfileJointStep
import Papers.WP.Proof.HigherOrder.ProfileJointRecipeStep
import Papers.WP.Proof.HigherOrder.FiniteDataStage

import Papers.WP.Proof.HigherOrder.FiniteDataTargetBridges

import Papers.WP.Proof.HigherOrder.FiniteDataInduction

/-! Proved finite algebra, actual operator recipes, and the common C.3 finite-data induction.
The final P-only producers in FiniteDataInduction inhabit both frozen finite-data targets.
Their only deferred input is the previously licensed Rouche theorem in actual kernel moments. -/
