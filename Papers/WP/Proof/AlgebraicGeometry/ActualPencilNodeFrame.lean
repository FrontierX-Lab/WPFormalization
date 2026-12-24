import Papers.WP.Proof.AlgebraicGeometry.ActualPencilNodeSpecialization
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilNodeRegrading
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilPrestableField

/-! An affine frame in the prescribed genus for every covering pair of a high power. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open PencilLift CategoryTheory.Limits
namespace NodeChart
variable {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n)
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev X := F.prestable.curve
private abbrev p := F.prestable.projection
local notation "O" => stableOpens F B
local notation "u" => stableTransition F B
local notation "v" => stablePower F B
local notation "L" => fun d => actualZariskiLinePowerSections O (v d) 1
local notation "D" => fun d => @actualZariskiLinePowerSections_nonvanishing (X F) (Fin B.size)
  O (v d) 1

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


theorem frame_genus {C : Coordinates (X F)} {m r : ℕ}
    (E : AffineFrame (p F) C (weight m r) none) : r = g := by
  let _ : IsProper (p F) := F.prestable.proper
  let e := asIso (pullback.fst (p F) (𝟙 _))
  have he : e.hom ≫ p F = pullback.snd (p F) (𝟙 _) :=
    pullback.condition.trans (Category.comp_id _)
  have h := E.prestable (actualStableGeometricFamily_atWorstNodal F)
  exact (prestableFieldFibre_of_iso h e he).genus.symm.trans
    (F.prestable.geometricFibres ℂ (𝟙 _)).genus

theorem units (d : ℕ) (i j : Fin B.size) : IsUnit (v d i j) :=
  (actualOpenFrameTransition O B.frame i j).isUnit.pow d

theorem chart_affine (hr : 2 < 2 * g + n) {d : ℕ} (hd : 2 ≤ d) (s : (L) d) :
    IsAffineOpen ((D) d s) := by
  let _ : IsProper (p F) := F.prestable.proper
  let _ : (X F).IsSeparated := ⟨by rw [← terminal.comp_from (p F)]; infer_instance⟩
  exact high_affine (p F) O u (fun i => (B.opens i).property)
    (fun i j => (actualOpenFrameTransition O B.frame i j).isUnit)
    (actualStableComplexLogarithmicProj_affinePositiveCover F B hr) d (by omega) s

set_option maxHeartbeats 1700000 in
-- Maintain the original degree and cohomological genus for every new choice of pole.
theorem pair_frame (hr : 2 < 2 * g + n) {d : ℕ} (hd : 2 ≤ d) (s t : (L) d)
    (hc : (D) d s ⊔ (D) d t = ⊤) :
    ∃ m : ℕ, Nonempty (AffineFrame (p F) (fromSections O (v d) (units F B d) s t
      (chart_affine F B hr hd s) (chart_affine F B hr hd t) hc) (weight m g) none) := by
  let _ : HasExt (AdditiveSheaves (X F)) := structureHasExt (X F)
  let _ : IsProper (p F) := F.prestable.proper
  let _ : (X F).IsSeparated := ⟨by rw [← terminal.comp_from (p F)]; infer_instance⟩
  have hdim := actualStableGeometricFamily_dimension F
  have hs := chart_affine F B hr hd s
  have ht := chart_affine F B hr hd t
  obtain ⟨m,r,_,_,⟨a⟩⟩ := exists_sectionFrame (p F) O (v d) B.covers (units F B d)
    (constants F) s t hc (affine_ne_top (p F) hdim hs) (affine_ne_top (p F) hdim ht)
    (finite_power F B d) (fun m hm => vanish F B hr d m hd hm)
  let E := affineFrame (p F) O (v d) (fun i => (B.opens i).property) (units F B d) s t hs ht hc a
  have he := frame_genus F E
  subst r
  exact ⟨m,⟨E⟩⟩

end NodeChart

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
