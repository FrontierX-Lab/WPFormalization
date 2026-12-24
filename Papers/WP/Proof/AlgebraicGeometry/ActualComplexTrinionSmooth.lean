import Papers.WP.Proof.AlgebraicGeometry.ActualComplexTrinionStableFamily
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber

/-! The standard actual trinion is smooth over the entire complex base.
Its three ordered marked points also give stability on the actual
irreducible components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry WP.Geometry.Prestable WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves

theorem originalProjectiveLine_smooth (L : Type) [Field L] :
    Smooth (lineStructureMorphism L) := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) (lineTwoChartCover L)]
  intro b
  change Smooth (linePolynomialChart L b ≫ lineStructureMorphism L)
  rw [linePolynomialChart_ground]
  have h : Algebra.Smooth L (Polynomial L) := {}
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr h)

/-- Smoothness of the actual whole relative family, at every point of
every complex base scheme. -/
theorem complexTrinionStableFamily_smooth {S : Scheme.{0}} (q : S ⟶ Spec (CommRingCat.of ℂ)) :
    Smooth (complexTrinionStableFamily q).prestable.projection := by
  let F := (complexTrinionStableFamily q).prestable
  let : Flat F.projection := F.flat
  let : LocallyOfFinitePresentation F.projection := F.lfp
  apply Smooth.of_smooth_fiberToSpecResidueField
  intro z
  let L := S.residueField z
  let y := S.fromSpecResidueField z
  change Smooth (pullback.snd (complexTrinionPrestableFamily q).projection y)
  rw [← complexTrinionGeometricFibreIso_ground q L y]
  let : Smooth (lineStructureMorphism L) := originalProjectiveLine_smooth L
  infer_instance

/-- The single actual component on the standard projective line has
all three distinct original special points. -/
private theorem projectiveLine_threeMarks_componentStable (L : Type) [Field L]
    (s : Fin 3 → (Spec (CommRingCat.of L) ⟶ projectiveLine L))
    (h : Pairwise fun i j => Disjoint (Set.range (s i)) (Set.range (s j))) :
    RationalComponentStable (lineStructureMorphism L) s := by
  let : IrreducibleSpace (projectiveLine L) := ProjectiveLineGeometry.projectiveLine_irreducible L
  intro Z hZ
  have hZ' : Z = Set.univ := by
    simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using hZ
  subst Z
  refine ⟨𝟙 _, inferInstance, Category.id_comp _, Set.range_id, ?_⟩
  have hSpecial : markedSet s ⊆ componentSpecialSet s Set.univ (𝟙 (projectiveLine L)) :=
    fun _ hx => Or.inl hx
  exact (markedSet_card_lower L _ h).trans (Set.encard_le_encard hSpecial)

/-- The actual three-marked trinion satisfies the original geometric
component criterion over every field of definition of a fibre. -/
def complexTrinionRationalStableFamily {S : Scheme.{0}} (q : S ⟶ Spec (CommRingCat.of ℂ)) :
    PointedRationalStableFamily S 3 where
  prestable := complexTrinionPrestableFamily q
  componentStable L _ y := by
    let a := (complexTrinionGeometricFibreMarkedIso q L y).symm
    let G := cartesianPrestableFamily (complexTrinionPrestableFamily q) y
    have hD : Pairwise fun i j => Disjoint (Set.range (complexTrinionProjectiveMarks L i))
        (Set.range (complexTrinionProjectiveMarks L j)) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      rintro z ⟨x,hx⟩ ⟨w,hw⟩
      have hMark (k : Fin 3) (v : Spec (CommRingCat.of L)) :
          a.iso.hom (complexTrinionProjectiveMarks L k v) = G.marks k v :=
        congrArg (fun f : Spec (CommRingCat.of L) ⟶ G.curve => f v) (a.marks k)
      exact (Set.disjoint_left.mp (G.disjoint hij))
        ⟨x,(hMark i x).symm.trans (congrArg a.iso.hom hx)⟩
        ⟨w,(hMark j w).symm.trans (congrArg a.iso.hom hw)⟩
    exact rationalComponentStable_transport L a.iso _ _ a.marks _ _ a.hom_over
      (projectiveLine_threeMarks_componentStable L _ hD)

end WP.AlgebraicGeometry.MarkedCurves
