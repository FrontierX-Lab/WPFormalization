import Papers.WP.Proof.AlgebraicGeometry.ActualDenseChartGraphCompactification
import Papers.WP.Proof.AlgebraicGeometry.ActualPolynomialAffineProperAmbient
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProperRelativeProduct
import Mathlib.AlgebraicGeometry.Noetherian

/-! The actual finite affine charts of a Noetherian irreducible scheme
supply a proper surjective Chow modification together with an open
embedding into a quasi-compact separated universally closed scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem dense_finite_openIntersection {X J : Type} [TopologicalSpace X] [Finite J]
    (V : J → Set X) (ho : ∀ j, IsOpen (V j)) (hd : ∀ j, Dense (V j)) :
    Dense (⋂ j, V j) := by
  classical
  let _ := Fintype.ofFinite J
  have H (s : Finset J) :
      Dense (⋂ j ∈ (s : Set J), V j) ∧ IsOpen (⋂ j ∈ (s : Set J), V j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s h ih =>
      rw [Finset.coe_insert, Set.biInter_insert]
      exact ⟨(hd j).inter_of_isOpen_left ih.1 (ho j), (ho j).inter ih.2⟩
  simpa only [Finset.coe_univ, Set.biInter_univ] using (H Finset.univ).1

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

include K

/-- An irreducible Noetherian separated scheme of finite type over the
actual affine base admits a proper surjective Chow modification. The
modification is an open of a separated universally closed ambient. -/
theorem exists_actualNoetherianIrreducibleChowCover {X : Scheme.{0}}
    (g : X ⟶ Spec (CommRingCat.of R))
    [IsNoetherian X] [IrreducibleSpace X] [IsSeparated g] [LocallyOfFiniteType g] :
    ∃ (Y Z : Scheme.{0}) (q : Y ⟶ X) (i : Y ⟶ Z) (pZ : Z ⟶ Spec (CommRingCat.of R)),
      IsProper q ∧ Surjective q ∧ IsOpenImmersion i ∧
      QuasiCompact pZ ∧ IsSeparated pZ ∧ UniversallyClosed pZ ∧ i ≫ pZ = q ≫ g := by
  classical
  let V := X.affineCover.finiteSubcover
  let W : X.OpenCover :=
    { I₀ := {i : V.I₀ // Nonempty (V.X i)}
      X i := V.X i
      f i := V.f i
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x ↦ ?_, inferInstance⟩
        obtain ⟨i, z, rfl⟩ := V.exists_eq x
        exact ⟨⟨i, ⟨z⟩⟩, z, rfl⟩ }
  let _ : Fintype W.I₀ := inferInstanceAs (Fintype {i : V.I₀ // Nonempty (V.X i)})
  let n := Fintype.card W.I₀
  let C : X.OpenCover := W.reindex (Fintype.equivFin W.I₀).symm
  have _ : Finite C.I₀ := inferInstanceAs (Finite (Fin n))
  have _ (i : C.I₀) : IsAffine (C.X i) := by
    change IsAffine (V.X ((Fintype.equivFin W.I₀).symm i).val)
    rw [X.affineCover.finiteSubcover_X]
    apply Scheme.isAffine_affineCover
  have hNonempty (i : C.I₀) : Nonempty (C.X i) := ((Fintype.equivFin W.I₀).symm i).property
  have hCompact (i : C.I₀) : Nonempty
      {m : Σ Q : Scheme.{0}, (Q ⟶ Spec (CommRingCat.of R)) × (C.X i ⟶ Q) //
        IsProper m.2.1 ∧ IsOpenImmersion m.2.2 ∧ m.2.2 ≫ m.2.1 = C.f i ≫ g} := by
    obtain ⟨Q, p, a, hp, ha, H⟩ :=
      exists_actualAffineFiniteType_openProperAmbient K R (C.f i ≫ g)
    exact ⟨⟨⟨Q, p, a⟩, hp, ha, H⟩⟩
  let T (i : C.I₀) := Classical.choice (hCompact i)
  let Q (i : C.I₀) := (T i).1.1
  let s (i : C.I₀) := (T i).1.2.1
  let b (i : C.I₀) := (T i).1.2.2
  have hb (i : C.I₀) : b i ≫ s i = C.f i ≫ g := (T i).2.2.2
  have hs (i : C.I₀) : IsProper (s i) := (T i).2.1
  have _ (i : C.I₀) : IsOpenImmersion (b i) := (T i).2.2.1
  have _ (i : C.I₀) : IsSeparated (s i) := (hs i).toIsSeparated
  have UOpen : IsOpen (⋂ i : C.I₀, Set.range (C.f i)) :=
    isOpen_iInter_of_finite fun _ ↦ IsOpenImmersion.isOpen_range _
  let U : X.Opens := ⟨_, UOpen⟩
  have hD : Dense (U : Set X) := dense_finite_openIntersection
    (fun i ↦ Set.range (C.f i)) (fun _ ↦ IsOpenImmersion.isOpen_range _)
    (fun i ↦ (IsOpenImmersion.isOpen_range (C.f i)).dense ((hNonempty i).elim fun x ↦ ⟨_, x, rfl⟩))
  let hLift (i : C.I₀) : Set.range U.ι ⊆ Set.range (C.f i) := by
    rw [Scheme.Opens.range_ι]
    exact Set.iInter_subset _ i
  let e (i : C.I₀) := IsOpenImmersion.lift (C.f i) U.ι (hLift i)
  have he (i : C.I₀) : e i ≫ C.f i = U.ι := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨P, p, r, hp, hr, hP⟩ := exists_actualFiniteProperRelativeProduct n Q s hs
  obtain ⟨a, ha, h⟩ := hP U.toScheme (U.ι ≫ g) (fun i ↦ e i ≫ b i)
    (fun i ↦ show (e i ≫ b i) ≫ s i = U.ι ≫ g by
      rw [Category.assoc, hb, ← Category.assoc, he])
  have _ : NoetherianSpace ↥U.toScheme :=
    U.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  exact exists_actualDenseChartGraph_compactification g p U a ha.symm
    C s b r e hD he hb hr h

end WP.AlgebraicGeometry.MarkedCurves
