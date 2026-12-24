import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleAffineFlat
import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkDivisorLine

/-! Genuine finite framed affine covers of the original Cartier line and
flatness of the actual coefficient modules on their affine subopens. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Set

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev unit (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf

/-- The original unit frame gives a frame on each actual smaller open. -/
def actualFramedSchemeOpen_restrict {X : Scheme.{0}} {U V : X.Opens} (h : V ≤ U)
    {M : X.Modules} (e : M.restrict U.ι ≅ unit U.toScheme) :
    M.restrict V.ι ≅ unit V.toScheme :=
  ((Scheme.Modules.overFunctorEquiv V).app M).symm ≪≫
    (Scheme.Modules.overEquiv V).functor.mapIso
      (actualOpenFrame_restrict h (actualOpenFrame_ofScheme e)) ≪≫
    (Scheme.Modules.overFunctorEquiv V).app (unit X) ≪≫ Scheme.Modules.restrictUnitIso V.ι

/-- The genuine positive mark line on any proper stable family over an affine
base has a finite cover by the actual affine opens with unit frames. -/
theorem exists_actualSingleMarkDivisor_finiteAffineFrames
    {S : Scheme.{0}} [IsAffine S] {g n : ℕ} (F : StableMarkedCurveFamily S g n) (k : Fin n) :
    ∃ (m : ℕ) (U : Fin m → F.prestable.curve.Opens),
      iSup U = ⊤ ∧ (∀ i, IsAffineOpen (U i)) ∧
        ∀ i, Nonempty ((actualSingleMarkDivisorLine F k).restrict (U i).ι ≅
          unit (U i).toScheme) := by
  classical
  let X := F.prestable.curve
  let q := F.prestable.projection
  let : IsProper q := F.prestable.proper
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
  choose U hx hU using actualSingleMarkDivisorLine_locallyTrivial_over_any_base F k
  let V (x : X) := (U x).val
  have hCov : (univ : Set X) ⊆ ⋃ x : X, (V x : Set X) := fun x _ => mem_iUnion.mpr ⟨x,hx x⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover (fun x : X => (V x : Set X))
    (fun x => (V x).isOpen) hCov
  let m := Fintype.card ↥T
  let e := (Fintype.equivFin ↥T).symm
  let W (i : Fin m) := V (e i).val
  refine ⟨m,W,?_,fun i => (U (e i).val).property,fun i => hU (e i).val⟩
  apply top_unique
  intro x hx'
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hT hx')
  obtain ⟨hiT,hiU⟩ := mem_iUnion.mp hi
  exact Opens.mem_iSup.mpr ⟨e.symm ⟨i,hiT⟩,by simpa [W] using hiU⟩

/-- Any original affine subopen of one chosen frame contributes a flat
module of actual line sections to the Čech complex. -/
theorem actualSingleMarkDivisor_framedSubopenSections_flat {R : Type} [CommRing R]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (k : Fin n)
    {U V : F.prestable.curve.Opens} (h : V ≤ U) (hV : IsAffineOpen V)
    (e : (actualSingleMarkDivisorLine F k).restrict U.ι ≅ unit U.toScheme) :
    Module.Flat R (((affineGroundModuleSheafFunctor F.prestable.projection).obj
      (actualSingleMarkDivisorLine F k)).obj.obj (op V)) := by
  let : Flat F.prestable.projection := F.prestable.flat
  exact actualGroundFramedAffineSections_flat F.prestable.projection hV
    (actualFramedSchemeOpen_restrict h e)

end WP.AlgebraicGeometry.MarkedCurves
