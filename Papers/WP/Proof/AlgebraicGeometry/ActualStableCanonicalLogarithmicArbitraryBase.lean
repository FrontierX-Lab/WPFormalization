import Papers.WP.Proof.AlgebraicGeometry.ActualStableCanonicalLogarithmicLine

/-! The original stable logarithmic line and its base change over arbitrary affine bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev X := F.prestable.curve

private theorem totalSeparated : (X F).IsSeparated := by
  let := F.prestable.proper
  refine ⟨?_⟩
  rw [← terminal.comp_from F.prestable.projection]
  infer_instance

private def canonicalFrames (x : X F) :
    ActualRelativeCanonicalModuleFrame F.prestable.projection x := by
  let := F.prestable.proper
  let := F.prestable.flat
  let := F.prestable.lfp
  exact actualRelativeCanonicalModuleFrameChoice_arbitraryBase F.prestable.projection
    (fun K _ f => (F.prestable.geometricFibres K f).nodal) x

/-- The actual affine canonical coefficient modules glued over the original arbitrary base. -/
def actualStableCanonicalModuleLine_arbitraryBase : (X F).Modules := by
  let := totalSeparated F
  exact actualCanonicalModuleAtlasLine (canonicalFrames F)

/-- The original canonical line over an arbitrary affine base has its literal rank-one frames. -/
theorem actualStableCanonicalModuleLine_rankOneFrames_arbitraryBase (x : X F) :
    ∃ U : (X F).Opens, x ∈ U ∧ Nonempty
      ((actualStableCanonicalModuleLine_arbitraryBase F).restrict U.ι ≅
        SheafOfModules.unit U.toScheme.ringCatSheaf) := by
  let := totalSeparated F
  let A := canonicalFrames F
  exact ⟨(A x).originalOpen, (A x).originalOpen_mem, ⟨actualCanonicalModuleAtlasLine_frame A x⟩⟩

/-- The canonical line twisted by the original ordered marking divisor over any affine base. -/
def actualStableCanonicalLogarithmicLine_arbitraryBase : (X F).Modules :=
  actualStableMarkedLogarithmicTwist F (actualStableCanonicalModuleLine_arbitraryBase F)

/-- The original canonical logarithmic line has one generator on actual opens. -/
theorem actualStableCanonicalLogarithmicLine_rankOneFrames_arbitraryBase (x : X F) :
    ∃ U : (X F).Opens, x ∈ U ∧ Nonempty
      ((actualStableCanonicalLogarithmicLine_arbitraryBase F).restrict U.ι ≅
        SheafOfModules.unit U.toScheme.ringCatSheaf) :=
  actualStableMarkedLogarithmicTwist_rankOneFrames F
    (actualStableCanonicalModuleLine_arbitraryBase F)
    (actualStableCanonicalModuleLine_rankOneFrames_arbitraryBase F) x

/-- A finite family of affine opens frames the actual stable logarithmic line
over the original arbitrary base. -/
structure ActualStableLogarithmicFiniteFramesArbitraryBase where
  size : ℕ
  opens : Fin size → (X F).affineOpens
  covers : (⨆ i, (opens i).val) = ⊤
  frame : ∀ i, (actualStableCanonicalLogarithmicLine_arbitraryBase F).over (opens i).val ≅
    SheafOfModules.unit ((X F).ringCatSheaf.over (opens i).val)

/-- Properness supplies the original finite affine frames over every affine base. -/
def actualStableLogarithmicFiniteFrames_arbitraryBase :
    ActualStableLogarithmicFiniteFramesArbitraryBase F := by
  classical
  have hLocal (x : X F) : ∃ U : (X F).affineOpens, x ∈ U.val ∧ Nonempty
      ((actualStableCanonicalLogarithmicLine_arbitraryBase F).over U.val ≅
        SheafOfModules.unit ((X F).ringCatSheaf.over U.val)) := by
    obtain ⟨V, hx, ⟨e⟩⟩ := actualStableCanonicalLogarithmicLine_rankOneFrames_arbitraryBase F x
    obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (U := V) hx
    exact ⟨⟨U, hU⟩, hxU, ⟨actualOpenFrame_restrict hUV (actualOpenFrame_ofScheme e)⟩⟩
  choose U hx frame using hLocal
  let : IsProper F.prestable.projection := F.prestable.proper
  let : CompactSpace (X F) := QuasiCompact.compactSpace_of_compactSpace F.prestable.projection
  have hCover : (univ : Set (X F)) ⊆ ⋃ x : X F, ((U x).val : Set (X F)) :=
    fun x _ => mem_iUnion.mpr ⟨x, hx x⟩
  have hFinite := isCompact_univ.elim_finite_subcover
    (fun x : X F => ((U x).val : Set (X F))) (fun x => (U x).val.isOpen) hCover
  let T := Classical.choose hFinite
  have hT := Classical.choose_spec hFinite
  let e := (Fintype.equivFin ↥T).symm
  refine ⟨Fintype.card ↥T, fun i => U (e i).val, ?_, fun i => (frame (e i).val).some⟩
  apply top_unique
  intro x hx'
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hT hx')
  obtain ⟨hiT, hiU⟩ := mem_iUnion.mp hi
  exact Opens.mem_iSup.mpr ⟨e.symm ⟨i, hiT⟩, by simpa using hiU⟩

/-- On a locally Noetherian base the arbitrary base construction has the same original line. -/
theorem actualStableCanonicalLogarithmicLine_arbitraryBase_eq
    [IsLocallyNoetherian (Spec (CommRingCat.of R))] :
    actualStableCanonicalLogarithmicLine_arbitraryBase F = actualStableCanonicalLogarithmicLine F :=
  rfl

section ScalarChange

variable (S : Type) [CommRing S] [Algebra R S]

private abbrev scalarMap := Spec.map (CommRingCat.ofHom (algebraMap R S))
private abbrev changedFamily := cartesianStableFamily F (scalarMap (R := R) S)
private abbrev sourceProjection := pullback.fst F.prestable.projection (scalarMap (R := R) S)

private def actualStableCanonicalModuleLine_scalarIso :
    (Scheme.Modules.pullback (sourceProjection F S)).obj
        (actualStableCanonicalModuleLine_arbitraryBase F) ≅
      actualStableCanonicalModuleLine_arbitraryBase (changedFamily F S) := by
  let := totalSeparated F
  exact actualCanonicalModuleAtlasLine_baseChangeIso (S := S)
    (canonicalFrames F) (canonicalFrames (changedFamily F S))

end ScalarChange

variable {S : Type} [CommRing S] (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))

/-- The original affine canonical line commutes with arbitrary affine base changes. -/
def actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase :
    (Scheme.Modules.pullback (pullback.fst F.prestable.projection f)).obj
        (actualStableCanonicalModuleLine_arbitraryBase F) ≅
      actualStableCanonicalModuleLine_arbitraryBase (cartesianStableFamily F f) := by
  letI := actualAffineMapAlgebra f
  rw [← actualAffineMapAlgebra_SpecMap f]
  exact actualStableCanonicalModuleLine_scalarIso F S

/-- The genuine original logarithmic twist commutes with arbitrary affine base changes. -/
def actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase :
    (Scheme.Modules.pullback (pullback.fst F.prestable.projection f)).obj
        (actualStableCanonicalLogarithmicLine_arbitraryBase F) ≅
      actualStableCanonicalLogarithmicLine_arbitraryBase (cartesianStableFamily F f) :=
  actualStableMarkedLogarithmicTwist_baseChangeIso F f
    (actualStableCanonicalModuleLine_arbitraryBase F)
    ≪≫ WP.Geometry.ModuleHomSheaf.Pullback.homIso (cartesianStableFamily F f).prestable.curve
      (Iso.refl _) (actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F f)

end WP.AlgebraicGeometry.MarkedCurves
