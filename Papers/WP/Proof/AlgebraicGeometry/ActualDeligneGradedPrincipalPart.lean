import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePowerCohomology
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePowerComplement
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCommonPrincipalPart
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionChartEvaluation

/-! Descent of principal parts from common frames to the original two graded rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open TopologicalSpace WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus

namespace Coefficients

variable {X : Scheme.{0}} {M N : X.Modules} {ι κ : Type}
    (O : ι → X.Opens) (F : Frames M O) (P : κ → X.Opens)
    (G : Frames N P) (a : M ⟶ N) (hO : iSup O = ⊤) (hP : iSup P = ⊤)

local notation "W" => joint O P
local notation "L" => jointLeft O F P
local notation "J" => jointRight O P G
local notation "hc" => joint_cover O P hO hP


variable {R : Type} [CommRing R] (p : X ⟶ Spec (CommRingCat.of R))
    {U : X.Opens} {i : ι} {j : κ} (hi : U ≤ O i) (hj : U ≤ P j) (t : Γ(X,U))
    (ht : ∃ w : Γ(X,U), IsUnit w ∧
      openCoefficientRestriction (le_inf hi hj)
        (value (joint O P) (jointLeft O F P) (jointRight O P G) a (i,j)) = w * t)
    {T : Scheme.{0}} (s : T ⟶ X) [IsClosedImmersion s]
    (hs : s ⁻¹ᵁ U = ⊤)
    (ho : ∀ (V : X.Opens), Disjoint (Set.range V.ι) (Set.range s) →
      IsIso ((Scheme.Modules.pullback V.ι).map a))
    (d : ℕ)

local notation "Old" => actualZariskiLineSectionRing_grade O (change O F) d
local notation "New" => actualZariskiLineSectionRing_grade P (change P G) d
private theorem iso_preimage (e : M ≅ N)
    (y : actualZariskiLineSectionRing P (change P G)) (hy : y ∈ New) :
    ∃ x ∈ Old, (viaIso O F P G hO hP e).hom x = y := by
  let f := actualRankOneSectionRing_isoOfSheafIso O F P G e hO hP
  refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
  apply (actualRankOneSectionRing_isoOfSheafIso_mem_grade O F P G e hO hP d _).mp
  change f (f.symm y) ∈ New
  rw [f.apply_symm_apply]
  exact hy

private theorem reframe_preimage {ν : Type} {Q : ν → X.Opens}
    {u : ∀ i j, Γ(X, O i ⊓ O j)} {v w : ∀ i j, Γ(X, P i ⊓ P j)}
    {z : ∀ i j, Γ(X, Q i ⊓ Q j)} (A : Graded O P u v) (B : Graded P P v w)
    (C : Graded P Q w z)
    (x : actualZariskiLineSectionRing O u) (y : actualZariskiLineSectionRing Q z)
    (r : actualZariskiLineSectionRing P v) (q : actualZariskiLineSectionRing P w)
    (hA : A.hom x = r) (hB : B.hom r = q) (hC : C.hom q = y) :
    (A.trans (B.trans C)).hom x = y :=
  (congrArg C.hom ((congrArg B.hom hA).trans hB)).trans hC

set_option maxHeartbeats 350000 in
-- Simultaneously compare the original and joint covers and their homogeneous inclusions.
include p ht hs ho in
theorem graded_recover (y : actualZariskiLineSectionRing P (change P G)) (hy : y ∈ New)
    (he : t ^ d ∣ coord P G hj y) :
    ∃ x ∈ Old, (gradedMap O F P G a hO hP).hom x = y := by
  let k : U ≤ W (i,j) := le_inf hi hj
  obtain ⟨z,hz,rfl⟩ := iso_preimage W J P G hc hP d (Iso.refl N) y hy
  rw [← coord_iso W J P G hc hP k hj (fun _ => rfl)] at he
  obtain ⟨v,rfl⟩ := hz
  obtain ⟨u,hu⟩ := common_recover W L J a p k t ht (actualSectionComplement s)
    (chart_complement s hs) (offSection W L J a s ho) d v he
  obtain ⟨x,hx,hxe⟩ := iso_preimage O F W L hO hc d (Iso.refl M)
    (DirectSum.of (actualZariskiLinePowerSections W (change W L)) d u) ⟨u,rfl⟩
  refine ⟨x,hx,?_⟩
  exact reframe_preimage O W (viaIso O F W L hO hc (Iso.refl M))
    (viaFrames W L a J) (viaIso W J P G hc hP (Iso.refl N)) x _
    (DirectSum.of (actualZariskiLinePowerSections W (change W L)) d u)
    (DirectSum.of (actualZariskiLinePowerSections W (change W J)) d v) hxe hu rfl

include hO hP p ht hs ho in
theorem graded_lift
    (hz : Subsingleton (actualNativeAffineModuleCohomology p (powers O F d) 1))
    (q : Γ(X,U)) : ∃ y ∈ New, t ^ d ∣ coord P G hj y - q := by
  let := structureHasExt X
  let k : U ≤ W (i,j) := le_inf hi hj
  have hM := vanishing_reframe O F W L hO hc p d hz
  obtain ⟨z,hz'⟩ := common_lift W L J a p k t ht (actualSectionComplement s)
    (chart_complement s hs) (offSection W L J a s ho) d hM q
  let B := viaIso W J P G hc hP (Iso.refl N)
  refine ⟨_, B.grade d _ ⟨z,rfl⟩, ?_⟩
  rw [coord_iso W J P G hc hP k hj (fun _ => rfl)] at hz'
  exact hz'

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
