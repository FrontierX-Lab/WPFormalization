import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutShortWords
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairOpen

/-! Primitive geodesics outside the indicated pair of ends. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric

open IsManifold Developing
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicBoundary
open scoped Real
local notation "πi" => (Complex.ofReal Real.pi * Complex.I)
local notation "tw" => (2 * Complex.ofReal Real.pi * Complex.I)
local notation "SL₂" => SL(2, ℝ)

open Leading.Fixed.Trinion.Walk
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicThin Axial Axial.Classification
variable {n : ℕ} {R₀ : CofiniteSurfaceGroup} {P : PeripheralSystem R₀.val n}
  (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "D₀" => Deck (Subtype.val R₀)
local notation "Y" => BorderedWP.markedImage ρ
local notation "M" => markedReferenceDeckEquiv ρ
local notation "Γ" => linearGroup (Y)


open WP.Geometry.HyperbolicMargulis Axial.PrimitiveRoots FreeLoops

open WP.V5.BoundaryRelabelProposal WP.V5.Stage1.MarkedPantsFamilyProposal
open BorderedWP.TraceCoordinates WP.V5.Local.MarkedReference
open WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
variable {g : ℕ}
local notation "X₀" => BorderedWP.MarkedRepresentation P 0


open WP.V5.Local.CoreMarking WP.V5.Local.ConformalWitness.ScreenedFiniteCap
namespace Outside


def Excluded (P : PeripheralSystem R₀.val n) (i j : Fin n) (d : D₀) : Prop :=
  ∀ a b : D₀, pslConjugateOrInverse (P.generator i) a →
    pslConjugateOrInverse (P.generator j) b → ¬ pslConjugateOrInverse d (b * a)

def allClasses (R₀ : CofiniteSurfaceGroup) := Quot (@pslConjugateOrInverse R₀.val)

def project (d : D₀) : allClasses R₀ := Quot.mk _ d

def curves (P : PeripheralSystem R₀.val n) (i j : Fin n) : Set (allClasses R₀) :=
  {w | ∃ d : D₀, IsAxial (d : PSL2) ∧ (∀ c : D₀, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d) ∧
    Excluded P i j d ∧ project d = w}

private theorem reverse_labels (e : MulAut (D₀)) (he : PreservesPeripheralLabels P e) :
    PreservesPeripheralLabels P e.symm := by
  intro i
  obtain ⟨b,hb⟩ := he i
  refine ⟨e.symm b⁻¹, e.injective ?_⟩
  simp only [map_mul,map_inv,MulEquiv.apply_symm_apply,hb]
  group

private theorem axial (e : MulAut (D₀)) (he : PreservesPeripheralLabels P e)
    (d : D₀) (hd : IsAxial (d : PSL2)) : IsAxial (e d : PSL2) := by
  have hn : (e d : PSL2) ≠ 1 := by
    intro h
    exact axial_ne_one hd (congrArg Subtype.val (e.injective ((Subtype.ext h).trans
      e.map_one.symm)))
  by_contra h
  have hpar := (parabolic_iff_not_axial_of_deck R₀.val _ (e d).property hn).mpr h
  obtain ⟨i,b,k,hk,hb⟩ := (P.complete (e d)).mp hpar
  obtain ⟨a,ha⟩ := reverse_labels e he i
  apply CuspLabels.parabolic_not_axial _ hd
  apply (P.complete d).mpr
  refine ⟨i,e.symm b * a,k,hk,?_⟩
  have hpow : (a * P.generator i * a⁻¹)^k = a * (P.generator i)^k * a⁻¹ :=
    (map_zpow (MulAut.conj a) (P.generator i) k).symm
  have hu := congrArg e.symm hb
  rw [MulEquiv.symm_apply_apply,map_mul,map_mul,map_zpow,map_inv,ha,hpow] at hu
  rw [hu]
  group

private theorem excluded (e : MulAut (D₀)) (he : PreservesPeripheralLabels P e)
    {i j : Fin n} {d : D₀} (hd : Excluded P i j d) : Excluded P i j (e d) := by
  have h (i : Fin n) (b : D₀) (hb : pslConjugateOrInverse (P.generator i) b) :
      pslConjugateOrInverse (P.generator i) (e.symm b) := by
    obtain ⟨a,ha⟩ := reverse_labels e he i
    exact pslConjugateOrInverse_equivalence.trans ⟨a,Or.inl ha⟩
      (pslConjugateOrInverse_map e.symm hb)
  intro a b ha hb hc
  apply hd _ _ (h _ _ ha) (h _ _ hb)
  simpa only [map_mul,MulEquiv.symm_apply_apply] using pslConjugateOrInverse_map e.symm hc

def reindex (e : MulAut (D₀)) : allClasses R₀ → allClasses R₀ :=
  Quot.lift (fun d => project (e d)) (fun _ _ h => Quot.sound (pslConjugateOrInverse_map e h))

theorem reindex_mem (e : MulAut (D₀)) (he : PreservesPeripheralLabels P e) {i j : Fin n}
    {w : allClasses R₀} (hw : w ∈ curves P i j) : reindex e w ∈ curves P i j := by
  obtain ⟨d,hd,hp,hx,rfl⟩ := hw
  refine ⟨e d,axial e he d hd,?_,excluded e he hx,rfl⟩
  intro b k hk hb
  exact hp (e.symm b) k hk (by
    rw [← map_pow,hb,MulEquiv.symm_apply_apply])

theorem reverse_reindex (e : MulAut (D₀)) (w : allClasses R₀) :
    reindex e.symm (reindex e w) = w := by
  obtain ⟨d,rfl⟩ := Quot.exists_rep w
  change project (e.symm (e d)) = project d
  rw [MulEquiv.symm_apply_apply]

def act (i j : Fin n) (e : MulAut (D₀)) (he : PreservesPeripheralLabels P e) :
    curves P i j ≃ curves P i j where
  toFun w := ⟨_,reindex_mem e he w.property⟩
  invFun w := ⟨_,reindex_mem e.symm (reverse_labels e he) w.property⟩
  left_inv w := Subtype.ext (reverse_reindex e w.val)
  right_inv w := Subtype.ext (reverse_reindex e.symm w.val)

end Outside

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
