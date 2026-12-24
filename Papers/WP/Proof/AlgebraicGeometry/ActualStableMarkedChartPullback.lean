import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerRepresentableDiagonal

/-! Pullback of a chart of the stable marked family stack along an arbitrary test family.
A test consists of two maps over the complex point and an actual marked isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S U V : Scheme.{0}} {g n : ℕ} (p : S ⟶ Spec (CommRingCat.of ℂ))
    (q : U ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily S g n) (G : StableMarkedCurveFamily U g n)

local notation "l" => pullback.fst p q
local notation "r" => pullback.snd p q

/-- The marked comparison over the product of the test scheme and the given chart. -/
abbrev actualStableChartComparison :=
  actualStableMarkedIsomorphismFppfSheaf (cartesianStableFamily F l) (cartesianStableFamily G r)

/-- A point of the comparison sheaf over a pair of maps is precisely a marked
isomorphism of the two directly pulled back families. -/
def actualStableChartPointEquiv (s : V ⟶ S) (t : V ⟶ U) (h : s ≫ p = t ≫ q) :
    (actualStableChartComparison p q F G).obj.obj (op (Over.mk (pullback.lift s t h))) ≃
      (cartesianStableFamily F s ⟶ cartesianStableFamily G t) := by
  let x := pullback.lift s t h
  let a := (cartesianStableFamilyComposition l x).app F ≪≫
    eqToIso (congrArg (cartesianStableFamily F) (pullback.lift_fst s t h))
  let b := (cartesianStableFamilyComposition r x).app G ≪≫
    eqToIso (congrArg (cartesianStableFamily G) (pullback.lift_snd s t h))
  exact (actualStableMarkedIsomorphismSheaf_section (cartesianStableFamily F l)
    (cartesianStableFamily G r) x).trans (a.homCongr b)

section Universal

variable {Y : Over (pullback p q)}

/-- A representing scheme carries an original universal comparison. Its pullbacks
along the unique lifts recover the prescribed marked isomorphisms on every test. -/
theorem actualStableChartUniversal
    (e : (actualStableChartComparison p q F G).obj.RepresentableBy Y) :
    ∃ a : (actualStableChartComparison p q F G).obj.obj (op Y),
      ∀ {W : Scheme.{0}} (s : W ⟶ S) (t : W ⟶ U) (h : s ≫ p = t ≫ q)
        (b : cartesianStableFamily F s ⟶ cartesianStableFamily G t),
        ∃! k : Over.mk (pullback.lift s t h) ⟶ Y,
          actualStableChartPointEquiv p q F G s t h
            ((actualStableChartComparison p q F G).obj.map k.op a) = b := by
  refine ⟨e.homEquiv (𝟙 Y), ?_⟩
  intro W s t h b
  let E := actualStableChartPointEquiv p q F G s t h
  let d := e.homEquiv (X := Over.mk (pullback.lift s t h))
  refine ⟨d.symm (E.symm b), ?_, ?_⟩
  · dsimp only
    rw [← e.homEquiv_comp, Category.comp_id]
    exact (congrArg E (d.apply_symm_apply _)).trans (E.apply_symm_apply b)
  · intro k hk
    rw [← e.homEquiv_comp, Category.comp_id] at hk
    exact d.eq_symm_apply.mpr (E.eq_symm_apply.mpr hk)

end Universal

/-- The pullback of any chart is a scheme over the test, with an affine,
finite type, formally unramified and locally quasi-finite map to the product. -/
theorem exists_actualStableChartPullback (hRange : 2 < 2 * g + n) :
    ∃ Y : Over (pullback p q),
      Nonempty ((actualStableChartComparison p q F G).obj.RepresentableBy Y) ∧
      IsAffineHom Y.hom ∧ LocallyOfFiniteType Y.hom ∧ FormallyUnramified Y.hom ∧
      LocallyQuasiFinite Y.hom :=
  exists_actualStableMarkedRepresentative_overComplexScheme
    (cartesianStableFamily F l) (cartesianStableFamily G r) (l ≫ p) hRange

end WP.AlgebraicGeometry.MarkedCurves
