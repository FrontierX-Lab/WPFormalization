import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableTwistPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCanonicalLogarithmicLine

/-! The original prestable logarithmic line and its base change over arbitrary affine bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog

open WP.Geometry.Prestable

variable {R : Type} [CommRing R] {g n : ℕ}
  (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)

private abbrev X := F.curve

private theorem totalSeparated : (X F).IsSeparated := by
  let := F.proper
  refine ⟨?_⟩
  rw [← terminal.comp_from F.projection]
  infer_instance

private def canonicalFrames (x : X F) :
    ActualRelativeCanonicalModuleFrame F.projection x := by
  let := F.proper
  let := F.flat
  let := F.lfp
  exact actualRelativeCanonicalModuleFrameChoice_arbitraryBase F.projection
    (fun K _ f => (F.geometricFibres K f).nodal) x

/-- The actual affine canonical coefficient modules glued over the original arbitrary base. -/
def canonicalModuleLine : (X F).Modules := by
  let := totalSeparated F
  exact actualCanonicalModuleAtlasLine (canonicalFrames F)

/-- The original canonical line over an arbitrary affine base has its literal rank-one frames. -/
theorem canonicalModuleLine_rankOneFrames (x : X F) :
    ∃ U : (X F).Opens, x ∈ U ∧ Nonempty
      ((canonicalModuleLine F).restrict U.ι ≅
        SheafOfModules.unit U.toScheme.ringCatSheaf) := by
  let := totalSeparated F
  let A := canonicalFrames F
  exact ⟨(A x).originalOpen, (A x).originalOpen_mem, ⟨actualCanonicalModuleAtlasLine_frame A x⟩⟩

/-- The canonical line twisted by the original ordered marking divisor over any affine base. -/
def canonicalLogarithmicLine : (X F).Modules :=
  markedLogarithmicTwist F (canonicalModuleLine F)

/-- The original canonical logarithmic line has one generator on actual opens. -/
theorem canonicalLogarithmicLine_rankOneFrames (x : X F) :
    ∃ U : (X F).Opens, x ∈ U ∧ Nonempty
      ((canonicalLogarithmicLine F).restrict U.ι ≅
        SheafOfModules.unit U.toScheme.ringCatSheaf) :=
  markedLogarithmicTwist_rankOneFrames F
    (canonicalModuleLine F)
    (canonicalModuleLine_rankOneFrames F) x

/-- A finite family of affine opens frames the actual prestable logarithmic line
over the original arbitrary base. -/
structure LogarithmicFiniteFrames where
  size : ℕ
  opens : Fin size → (X F).affineOpens
  covers : (⨆ i, (opens i).val) = ⊤
  frame : ∀ i, (canonicalLogarithmicLine F).over (opens i).val ≅
    SheafOfModules.unit ((X F).ringCatSheaf.over (opens i).val)

/-- Properness supplies the original finite affine frames over every affine base. -/
def logarithmicFiniteFrames :
    LogarithmicFiniteFrames F := by
  classical
  have hLocal (x : X F) : ∃ U : (X F).affineOpens, x ∈ U.val ∧ Nonempty
      ((canonicalLogarithmicLine F).over U.val ≅
        SheafOfModules.unit ((X F).ringCatSheaf.over U.val)) := by
    obtain ⟨V, hx, ⟨e⟩⟩ := canonicalLogarithmicLine_rankOneFrames F x
    obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (U := V) hx
    exact ⟨⟨U, hU⟩, hxU, ⟨actualOpenFrame_restrict hUV (actualOpenFrame_ofScheme e)⟩⟩
  choose U hx frame using hLocal
  let : IsProper F.projection := F.proper
  let : CompactSpace (X F) := QuasiCompact.compactSpace_of_compactSpace F.projection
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
section ScalarChange

variable (S : Type) [CommRing S] [Algebra R S]

private abbrev scalarMap := Spec.map (CommRingCat.ofHom (algebraMap R S))
private abbrev changedFamily := cartesianPrestableFamily F (scalarMap (R := R) S)
private abbrev sourceProjection := pullback.fst F.projection (scalarMap (R := R) S)

private def canonicalModuleLine_scalarIso :
    (Scheme.Modules.pullback (sourceProjection F S)).obj
        (canonicalModuleLine F) ≅
      canonicalModuleLine (changedFamily F S) := by
  let := totalSeparated F
  exact actualCanonicalModuleAtlasLine_baseChangeIso (S := S)
    (canonicalFrames F) (canonicalFrames (changedFamily F S))

end ScalarChange

variable {S : Type} [CommRing S] (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))

/-- The original affine canonical line commutes with arbitrary affine base changes. -/
def canonicalModuleLine_baseChangeIso :
    (Scheme.Modules.pullback (pullback.fst F.projection f)).obj
        (canonicalModuleLine F) ≅
      canonicalModuleLine (cartesianPrestableFamily F f) := by
  letI := actualAffineMapAlgebra f
  rw [← actualAffineMapAlgebra_SpecMap f]
  exact canonicalModuleLine_scalarIso F S

/-- The genuine original logarithmic twist commutes with arbitrary affine base changes. -/
def canonicalLogarithmicLine_baseChangeIso :
    (Scheme.Modules.pullback (pullback.fst F.projection f)).obj
        (canonicalLogarithmicLine F) ≅
      canonicalLogarithmicLine (cartesianPrestableFamily F f) :=
  markedLogarithmicTwist_baseChangeIso F f
    (canonicalModuleLine F)
    ≪≫ WP.Geometry.ModuleHomSheaf.Pullback.homIso (cartesianPrestableFamily F f).curve
      (Iso.refl _) (canonicalModuleLine_baseChangeIso F f)

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog
