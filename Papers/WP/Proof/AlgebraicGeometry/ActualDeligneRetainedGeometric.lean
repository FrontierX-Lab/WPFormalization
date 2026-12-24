import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedNumerical
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePrestablePowerVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableGeometricFibreStructure
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableClosedVanishing
import Papers.WP.Proof.AlgebraicGeometry.StableFamilyBaseChangeCoherence

/-! Selected logarithmic powers on the original geometric fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.AlgebraicGeometry.CurveGenus

local notation:max "pt " R:max => Spec (CommRingCat.of R)


open WP.Geometry.GroundSections WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.ProjectiveH1 WP.Geometry.ModuleHomSheaf.Gluing


open PrestableLog
variable {K : Type} [Field K] [CharZero K] {g m : ℕ}
  (F : StableMarkedCurveFamily (pt K) g (m + 1))
  (k : Fin (m + 1)) (A : LogarithmicFiniteFrames (omitMark F k))

private abbrev q := F.prestable.projection
private abbrev X := F.prestable.curve
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(X F, O F k A i ⊓ O F k A j) :=
  (actualOpenFrameTransition (O F k A) A.frame i j).val
private abbrev Power (d : ℕ) := actualZariskiGluedLine (O F k A) (fun i j => u F k A i j ^ d)

omit [CharZero K] in
private theorem finite_marked [IsAlgClosed K] :
    Finite (MarkedFamilyIso (q F) (q F) F.prestable.marks F.prestable.marks) := by
  let b := 𝟙 (pt K)
  let G := cartesianStableFamily F b
  let _ : Finite (G ⟶ G) := F.stable K b
  let a := cartesianStableFamilyIdentity.app F
  refine Finite.of_injective (fun x : F ⟶ F => (a.hom ≫ x ≫ a.inv : G ⟶ G)) ?_
  intro x y h
  exact (cancel_mono a.inv).mp ((cancel_epi a.hom).mp h)

set_option maxRecDepth 2800 in
set_option maxHeartbeats 2700000 in
-- Use the components of the given stable family, keeping the same total curve after deletion.
theorem native_zero_geometric [IsAlgClosed K]
    (hr : 2 < 2 * g + m) (d : ℕ) (hd : 2 ≤ d) :
    Subsingleton (actualNativeAffineModuleCohomology (q F) (Power F k A d) 1) ∧
      actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex
        ((affineGroundModuleSheafFunctor (q F)).obj (Power F k A d)) (O F k A)) := by
  let _ : IsProper (q F) := F.prestable.proper
  let _ : Flat (q F) := F.prestable.flat
  let _ : LocallyOfFinitePresentation (q F) := F.prestable.lfp
  let _ : GeometricallyReduced (q F) := F.prestable.reduced
  let _ : IsLocallyNoetherian (X F) := LocallyOfFiniteType.isLocallyNoetherian (q F)
  let _ : CompactSpace (X F) := QuasiCompact.compactSpace_of_compactSpace (q F)
  let _ : IsNoetherian (X F) := ⟨⟩
  let _ : IsReduced (X F) := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (q F)
  let _ : (X F).IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  let _ : ConnectedSpace (X F) :=
    (pullback.fst (q F) (𝟙 (pt K))).homeomorph.connectedSpace_iff.mp
      (actualPointedPrestableGeometricFibre_connectedSpace F.prestable (𝟙 _))
  let _ := finite_marked F
  let p := pullback.fst (q F) (𝟙 (pt K))
  have hp : p ≫ q F = pullback.snd (q F) (𝟙 _) := by
    rw [pullback.condition, Category.comp_id]
  have he : inv p ≫ pullback.snd (q F) (𝟙 _) = q F := by
    rw [← hp, IsIso.inv_hom_id_assoc]
  let P := prestableFieldFibre_of_iso (F.prestable.geometricFibres K (𝟙 _)) (asIso p).symm he
  let C := IrreducibleComponent (X F)
  let _ : Finite C := (NoetherianSpace.finite_irreducibleComponents (α := ↥(X F))).to_subtype
  let x := Classical.arbitrary ↥(X F)
  let _ : Nonempty C :=
    ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩⟩
  let _ : Fintype C := Fintype.ofFinite C
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Fintype.card_pos (α := C)))
  let e := (finCongr hn.symm).trans (Fintype.equivFin C).symm
  have h := retained_components F e k hr P.nodal P.dimension.le P.genus
  let _ : IsReduced (omitMark F k).curve := inferInstanceAs (IsReduced (X F))
  let _ : IsNoetherian (omitMark F k).curve := inferInstanceAs (IsNoetherian (X F))
  let _ : ConnectedSpace (omitMark F k).curve := inferInstanceAs (ConnectedSpace (X F))
  have hN := native_zero (omitMark F k) e (O F k A) A.frame A.covers P h d hd
  let _ : (Power F k A d).IsLocallyFree :=
    actualZariskiLinePower_locallyFree (O F k A) A.frame A.covers d
  exact ⟨hN, actualNodal_orderedCech_positiveExact_of_nativeH1_zero (q F)
    P.nodal P.dimension.le e (Power F k A d) (O F k A) A.covers
    (fun i => (A.opens i).property) hN⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
