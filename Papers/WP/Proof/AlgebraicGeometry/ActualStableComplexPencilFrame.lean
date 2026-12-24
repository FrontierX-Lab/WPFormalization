import Mathlib.Analysis.Complex.Polynomial.Basic
import Papers.WP.Proof.AlgebraicGeometry.ActualGeometricCoveringPencil
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSectionFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexLogarithmicProj
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicUniformNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableFramedSectionsFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualProperConnectedGroundConstants
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedConnectedFibreComposition

/-! A free homogeneous pencil frame for every stable marked curve over the complex field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n)
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase F)

abbrev stableOpens (i : Fin B.size) := (B.opens i).val

private abbrev X := F.prestable.curve
private abbrev p := F.prestable.projection

abbrev stableTransition (i j : Fin B.size) :
    Γ(X F, stableOpens F B i ⊓ stableOpens F B j) :=
  actualOpenFrameTransition (stableOpens F B) B.frame i j

abbrev stablePower (d : ℕ) := powerTransition (stableOpens F B) (stableTransition F B) d

local notation "O" => stableOpens F B
local notation "u" => stableTransition F B
local notation "v" => stablePower F B

private theorem constants : Function.Bijective (affineGroundConstantsTop (p F)) := by
  let _ : IsProper (p F) := F.prestable.proper
  let _ : Flat (p F) := F.prestable.flat
  let _ : GeometricallyReduced (p F) := F.prestable.reduced
  let _ : GeometricallyConnected (p F) := F.prestable.connected
  let _ : ConnectedSpace (X F) :=
    actualConnectedSpace_of_closedGeometricallyConnected (p F) (p F).isClosedMap
  let _ : IsReduced (X F) := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (p F)
  exact actualProperConnectedReduced_groundConstants_bijective (p F)

private theorem power_eq (d m : ℕ) :
    (fun i j => v d i j ^ m) = (fun i j => u i j ^ (d * m)) :=
  funext fun _ => funext fun _ => (pow_mul _ _ _).symm

private theorem finite_power (d m : ℕ) :
    Module.Finite ℂ (actualAffinePowerSections (p F) O (v d) m) := by
  unfold actualAffinePowerSections
  rw [power_eq F B]
  exact actualPrestableFramedPower_globalSections_finite F.prestable O B.frame B.covers _

private theorem vanish (hr : 2 < 2 * g + n) (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m) :
    Subsingleton (actualNativeAffineModuleCohomology (p F)
      (actualZariskiGluedLine O (fun i j => v d i j ^ m)) 1) := by
  rw [power_eq F B]
  exact (actualStableGeometricLogarithmic_uniformVanishing F B hr (d * m)
    (hd.trans (Nat.le_mul_of_pos_right _ hm))).1

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2000000 in
-- The sheaf and the graded module comparisons all use the same original power frames.
/-- For every stable complex curve, including nodal fibres and arbitrary markings,
a power of its logarithmic line has a covering pencil and a free homogeneous frame. -/
theorem exists_stablePencilFrame (hr : 2 < 2 * g + n) :
    ∃ (d : ℕ) (_ : 2 ≤ d),
      let G := actualAffineSectionRing_grade (p F) O (v d)
      let e := actualAffineSectionRing_gradeInclusion (p F) O (v d) 1
      ∃ s t : actualZariskiLinePowerSections O (v d) 1,
        IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O (v d) s) ∧
        IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O (v d) t) ∧
        actualZariskiLinePowerSections_nonvanishing O (v d) s ⊔
          actualZariskiLinePowerSections_nonvanishing O (v d) t = ⊤ ∧
        ∃ m r : ℕ, Module.finrank ℂ (G 1) = 2 + m ∧ Module.finrank ℂ (G 2) = 3 + (m * 2 + r) ∧
          Nonempty (Frame ℂ G (e s) (e t) (weight m r) none) := by
  let _ : HasExt (AdditiveSheaves (X F)) := structureHasExt (X F)
  let _ : IsProper (p F) := F.prestable.proper
  let _ : (X F).IsSeparated := ⟨by rw [← terminal.comp_from (p F)]; infer_instance⟩
  let _ : IsLocallyNoetherian (X F) := LocallyOfFiniteType.isLocallyNoetherian (p F)
  let _ : CompactSpace (X F) := QuasiCompact.compactSpace_of_compactSpace (p F)
  let _ : IsNoetherian (X F) := ⟨⟩
  have ha (i) : IsAffineOpen ((⊤ : (X F).Opens) ⊓ O i) := by
    rw [top_inf_eq]
    exact (B.opens i).property
  have hj (i j) : IsAffineOpen ((⊤ : (X F).Opens) ⊓ (O i ⊓ O j)) := by
    rw [top_inf_eq]
    exact (B.opens i).property.inf (B.opens j).property
  have hu (i j) : IsUnit (u i j) := (actualOpenFrameTransition O B.frame i j).isUnit
  obtain ⟨d, hd, s, t, hs, ht, hc⟩ := exists_geometric_pencil (p F) O u
    (actualStableGeometricFamily_atWorstNodal F) ha hj hu
    (actualStableComplexLogarithmicProj_affinePositiveCover F B hr)
  refine ⟨d, hd, s, t, hs, ht, hc, ?_⟩
  have hdim := actualStableGeometricFamily_dimension F
  exact exists_sectionFrame (p F) O (v d) B.covers (fun i j => (hu i j).pow d)
    (constants F) s t hc (affine_ne_top (p F) hdim hs) (affine_ne_top (p F) hdim ht)
    (finite_power F B d) (fun m hm => vanish F B hr d m hd hm)

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
