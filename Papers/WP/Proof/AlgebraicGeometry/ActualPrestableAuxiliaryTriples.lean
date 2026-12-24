import Papers.WP.Proof.AlgebraicGeometry.ActualGeometricIrreducibleScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedComponentAutomorphisms
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestablePointedArbitraryStability

/-! Auxiliary triples suffice after arbitrary extensions of an algebraically closed field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary

open IsLocalRing TopologicalSpace SepTree Scheme.IdealSheafData
local notation:max "pt " R:max => Spec (CommRingCat.of R)
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] {X U : Scheme.{0}}
    (p : X ⟶ pt K) [LocallyOfFiniteType p] (b : pt L ⟶ pt K)

theorem component_over (Z : Set ↥(pullback p b)) (hZ : Z ∈ irreducibleComponents _) :
    ∃ C ∈ irreducibleComponents X, (pullback.fst p b) ⁻¹' C ⊆ Z := by
  let f := pullback.fst p b
  obtain ⟨C,hC,hs⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
    (hZ.1.image f f.continuous.continuousOn)
  let T : Closeds X := ⟨C,isClosed_of_mem_irreducibleComponents C hC⟩
  let I := vanishingIdeal T
  let i := I.subschemeι
  have hi : Set.range i = C := I.range_subschemeι
  let _ : IsReduced I.subscheme := vanishingIdeal_subscheme_isReduced T
  let _ : IsIntegral I.subscheme := actualReducedClosedComponent_isIntegral i (hi.symm ▸ hC)
  let D := pullback (i ≫ p) b
  let u := pullback.fst (i ≫ p) b
  let v := pullback.snd (i ≫ p) b
  let w : D ⟶ pullback p b := pullback.lift (u ≫ i) v
    ((Category.assoc _ _ _).trans pullback.condition)
  have hb : IsPullback u (w ≫ pullback.snd p b) (i ≫ p) b := by
    rw [show w ≫ pullback.snd p b = v from pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  have H : IsPullback u w i f :=
    hb.of_bot (pullback.lift_fst _ _ _).symm (.of_hasPullback p b)
  have hw : Set.range w = f ⁻¹' C := by
    simpa only [Set.preimage_univ, Set.image_univ, hi] using
      (Scheme.image_preimage_eq_of_isPullback H (Set.univ : Set I.subscheme))
  let _ : IrreducibleSpace ↥D := StableReal.irreducible_base_change (i ≫ p) b
  have h : IsIrreducible (f ⁻¹' C) := by
    rw [← hw]
    have hs := ((irreducibleSpace_def ↥D).mp inferInstance).image w w.continuous.continuousOn
    change IsIrreducible (w '' Set.univ) at hs
    rwa [Set.image_univ] at hs
  exact ⟨C,hC,hZ.2 h (fun x hx => hs (Set.mem_image_of_mem f hx))⟩

variable {g n : ℕ}

theorem marked_geometric (F : PointedPrestableFamily (pt K) g n) (r : pt K ⟶ pt ℚ)
    (h : ∀ C ∈ irreducibleComponents ↥F.curve,
      ∃ a : Fin 3 ↪ Fin n, ∀ i, F.marks (a i) (closedPoint K) ∈ C) :
    HasFiniteGeometricAutomorphisms F := by
  apply three_special_stable r F
  intro E _ _ y Z hZ
  let _ := F.lfp
  obtain ⟨C,hC,hsub⟩ := component_over F.projection y Z hZ
  obtain ⟨a,ha⟩ := h C hC
  let A := cartesianPrestableFamily F y
  let v (i : Fin 3) := A.marks (a i) (closedPoint E)
  refine ⟨v, ?_, fun i => ⟨hsub ?_, Or.inl ⟨a i,rfl⟩⟩⟩
  · intro i j hij
    by_contra hn
    exact Set.disjoint_left.mp (A.disjoint (a.injective.ne hn))
      (Set.mem_range_self (closedPoint E)) ⟨closedPoint E,hij.symm⟩
  · change (fibreMarks F y (a i) ≫ pullback.fst F.projection y) (closedPoint E) ∈ C
    rw [show fibreMarks F y (a i) ≫ pullback.fst F.projection y = y ≫ F.marks (a i) from
      cartesianMarks_fst F.projection y F.marks F.section_eq (a i),Scheme.Hom.comp_apply,
      Subsingleton.elim (y (closedPoint E)) (closedPoint K)]
    exact ha i

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary
