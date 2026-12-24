import Papers.WP.Proof.External.Classical.ActualNegativeTwistAddition

/-! Restriction and point-cut sequences on the entire negative axis. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves

namespace WP.NefFoundations.NativeCuts

variable {X : Scheme.{0}}

/-- Transport a geometric restriction sequence along three isomorphisms. -/
theorem RestrictionSequence.transport {A B C A' B' C' : X.Modules}
    (h : RestrictionSequence A B C) (a : A' ≅ A) (b : B' ≅ B) (c : C' ≅ C) :
    RestrictionSequence A' B' C' := by
  obtain ⟨f, g, w, hs⟩ := h
  let S := ShortComplex.mk f g w
  let T := ShortComplex.mk (a.hom ≫ f ≫ b.inv) (b.hom ≫ g ≫ c.inv)
    (by simp [Category.assoc, reassoc_of% w])
  let E : T ≅ S := ShortComplex.isoMk a b c (by simp [S, T]) (by simp [S, T])
  exact ⟨T.f, T.g, T.zero, ShortComplex.shortExact_of_iso E.symm hs⟩

variable {K : Type} [Field K] {q : X ⟶ Spec (CommRingCat.of K)}
    (L : X.Modules) {ι : Type} (O : ι → X.Opens) (ho : iSup O = ⊤)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

include ho in
/-- Every negative-axis step from one original restriction. -/
theorem negativeTwist_step_sequence {A B : X.Modules}
    (h : RestrictionSequence (negativeTwist L B O F 1) B A) (i : ℕ) :
    RestrictionSequence (negativeTwist L B O F (i + 1)) (negativeTwist L B O F i)
      (negativeTwist L A O F i) :=
  (h.twist (columnPower L O F i) O ho (actualFramedLinePower_overFrame L O F i)).transport
    (negativeTwist_add L O F ho B i 1) (Iso.refl _) (Iso.refl _)

include ho in
/-- The same finite cut gives each successive point step on the curve. -/
theorem negativeTwist_step_point {B : X.Modules} {C : SurfacePointCut q}
    (h : RestrictionSequence (negativeTwist L B O F 1) B (pointSheaf C)) (i : ℕ) :
    RestrictionSequence (negativeTwist L B O F (i + 1)) (negativeTwist L B O F i)
      (pointSheaf C) :=
  (negative_power_point_sequence L O ho F h i).transport
    (negativeTwist_add L O F ho B i 1) (Iso.refl _) (Iso.refl _)

include ho in
/-- The X-direction of the actual grid follows from restrictions on the M-axis. -/
theorem twistGrid_row_sequence (M : X.Modules) {κ : Type} (P : κ → X.Opens)
    (G : ∀ j, M.over (P j) ≅ SheafOfModules.unit (X.ringCatSheaf.over (P j)))
    (j : ℕ) {A : X.Modules}
    (h : RestrictionSequence (negativeTwist L (columnPower M P G j) O F 1)
      (columnPower M P G j) A) (i : ℕ) :
    RestrictionSequence (twistGrid L M O P F G (i + 1) j)
      (twistGrid L M O P F G i j) (negativeTwist L A O F i) :=
  negativeTwist_step_sequence L O ho F h i

end WP.NefFoundations.NativeCuts
