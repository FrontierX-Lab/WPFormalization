import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutShortWindow

/-! Intersection with a cuff of a maximal family on the moving surface. -/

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


private theorem meets_marked_cut (D : ReferencePants R₀ P g)
    (a : PSLAxis (Y)) (ha : InjOn (projection (Y) ∘ a.axis) (Ico 0 a.period))
    (hd : IsAxial ((M).symm a.deck : PSL2)) :
    ∃ i, ∃ s : ℝ, ∃ z ∈ axisSet (ρ.val.hom (D.axis i).deck),
      projection (Y) (a.axis s) = projection (Y) z := by
  let l := classicalLift (Deck R₀.val) R₀.val.property.2
  let := classicalLift_discrete (Deck R₀.val) R₀.val.property.2
  let := classicalLift_free (Deck R₀.val) R₀.val.property.2
  obtain ⟨F,_,hF⟩ := ρ.property.marking
  obtain ⟨B,hB,hS⟩ := exists_geometrically_transported_simple_axes R₀.val (Y) D.axis
    ⟨D.simple,D.disjoint⟩ (M) F hF (fun i => marked_reference_axis_is_axial ρ l (D.axis i))
  by_contra! h
  have hdis (i) : Disjoint (curveTrace a) (curveTrace (B i)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,⟨s,rfl⟩,rfl⟩ ⟨_,⟨t,rfl⟩,he⟩
    refine h i s ((B i).axis t) ?_ he.symm
    change (B i).axis t ∈ axisSet ((M) (D.axis i).deck : PSL2)
    rw [← hB, axisSet_eq_range _ _ (B i).isometry _ (B i).period_pos (B i).translates]
    exact ⟨t,rfl⟩
  let A : Fin (pantsDimension g n + 1) → PSLAxis (Y) := Fin.lastCases a B
  have hSimple : IsSimpleCut (Y) A := by
    constructor
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have ha' : InjOn (fun t => projection (Y) (a.axis t)) (Ico 0 a.period) := ha
        simpa only [A,Fin.lastCases_last] using ha'
      · simpa only [A,Fin.lastCases_castSucc] using hS.1 j
    · intro i j
      refine Fin.lastCases ?_ (fun k => ?_) i
      · refine Fin.lastCases ?_ (fun k => ?_) j
        · exact fun hne => (hne rfl).elim
        · intro _
          simp only [A,Fin.lastCases_last,Fin.lastCases_castSucc]
          exact hdis k
      · refine Fin.lastCases ?_ (fun q => ?_) j
        · intro _
          simp only [A,Fin.lastCases_last,Fin.lastCases_castSucc]
          exact (hdis k).symm
        · intro hne
          simp only [A,Fin.lastCases_castSucc]
          exact hS.2 k q (fun he => hne (congrArg Fin.castSucc he))
  have he (b : Deck (Y)) (z : ℍ) :
      F.symm ((b : PSL2) • z) = ((M).symm b : PSL2) • F.symm z := by
    apply F.injective
    rw [F.apply_symm_apply,hF,F.apply_symm_apply]
    exact congrArg (fun e : Deck (Y) => (e : PSL2) • z) ((M).apply_symm_apply b).symm
  have hax (i) : IsAxial ((M).symm (A i).deck : PSL2) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [A, Fin.lastCases_last] using hd
    simp only [A, Fin.lastCases_castSucc, hB, MulEquiv.symm_apply_apply]
    exact ⟨_,(D.axis j).isometry,_,(D.axis j).period_pos,(D.axis j).translates⟩
  obtain ⟨C,_,hC⟩ := exists_geometrically_transported_simple_axes (Y) R₀.val A hSimple
    (M).symm F.symm he hax
  exact Nat.not_succ_le_self _ (actual_original_simple_cut_rank_le_pants_dimension l D C hC)


theorem short_crosses (D : ReferencePants R₀ P g)
    (d : D₀) (hd : IsAxial (d : PSL2))
    (hp : ∀ c : D₀, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d)
    (hu : physicalLength (ρ.val.hom d) < 1 / 2) :
    ∃ i, ∃ b : D₀, ∃ z ∈ axisSet (ρ.val.hom (D.axis i).deck),
      dist z (ρ.val.hom (b * d * b⁻¹) • z) < 1 / 2 := by
  let l := classicalLift (Deck R₀.val) R₀.val.property.2
  let := classicalLift_discrete (Deck R₀.val) R₀.val.property.2
  let := classicalLift_free (Deck R₀.val) R₀.val.property.2
  have hax : IsAxial (ρ.val.hom d) := by
    obtain ⟨a,ha,L,hL,ht⟩ := hd
    exact marked_reference_axis_is_axial ρ l ⟨d,a,ha,L,hL,ht,hp⟩
  have ht : 2 < |Matrix.trace (lift ρ d).val.val| := by
    apply (isAxial_mk_iff _).mp
    have hf : ((lift ρ d).val : PSL2) = ρ.val.hom d :=
      ((classicalLift (Deck (Y)) (Y).property.2).projects _).trans (lift_eval ρ d)
    rwa [hf]
  let c := lift ρ d
  have hP : translationLength c.val < 1 / 2 := by
    unfold physicalLength at hu
    unfold translationLength c
    simpa only [lift_smul] using hu
  have hn (b : Γ) (k : ℕ) (hk : 2 ≤ k) : b ^ k ≠ c := by
    obtain ⟨a,rfl⟩ := (lift ρ).surjective b
    exact fun hw => hp a k hk ((lift ρ).injective ((map_pow _ _ _).trans hw))
  let A : PSLAxis (Y) := {
    deck := (M) d
    axis := hyperbolicAxis c.val ht
    isometry := isometry_hyperbolicAxis _ _
    period := translationLength c.val
    period_pos := translationLength_pos _ ht
    translates := fun s => (lift_smul ρ d _).symm.trans (hyperbolicAxis_translates _ ht s)
    primitive := by
      intro a k hk
      obtain ⟨b,rfl⟩ := (M).surjective a
      exact fun hw => hp b k hk ((M).injective ((map_pow _ _ _).trans hw)) }
  have hs : IsSimpleCut (Y) (fun _ : Fin 1 => A) := by
    refine ⟨fun _ s h₁ t h₂ he => ?_,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    apply short_axis_injOn (Γ) c A.axis A.isometry A.period A.period_pos hP
      (hyperbolicAxis_translates _ ht) hn h₁ h₂
    obtain ⟨a,ha⟩ := (Representation.projection_eq_iff (Y) (A.axis s) (A.axis t)).mp he
    obtain ⟨b,rfl⟩ := (M).surjective a
    exact (OrbitSurface.projection_eq_iff (Γ) _ _).mpr ⟨lift ρ b,(lift_smul ρ b _).trans ha⟩
  have hy : (M).symm A.deck = d := (M).symm_apply_apply d
  obtain ⟨i,s,z,hz,he⟩ := meets_marked_cut ρ D A (hs.1 0) (by rw [hy]; exact hd)
  obtain ⟨m,hm⟩ := (Representation.projection_eq_iff (Y) _ _).mp he
  obtain ⟨b,rfl⟩ := (M).surjective m
  refine ⟨i,b,z,hz,?_⟩
  change ρ.val.hom b • A.axis s = z at hm
  rw [map_mul,map_mul,map_inv,← hm,mul_smul,inv_smul_smul,mul_smul,
    (isometry_smul ℍ _).dist_eq]
  change dist (A.axis s) ((A.deck : PSL2) • A.axis s) < _
  rw [A.translates,A.isometry.dist_eq,Real.dist_eq,abs_of_nonpos (by linarith [A.period_pos])]
  have hl : A.period < 1 / 2 := hP
  linarith

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
