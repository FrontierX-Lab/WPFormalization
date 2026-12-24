import Papers.WP.Proof.Local.ActualCutFibres.Holonomy

/-! The actual intrinsic scalar descends by Quot.lift through the genuine
marking relation. These are algebraic descent/restriction results ONLY.
No topological-Borel descent is silently added. The generic invariance proof
will be supplied by Local's TRUE support-fibre producer in the actual wrapper. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.ActualCutFibres
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
  (Phi : {Gamma : SurfaceGroup // (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty} → ℝ≥0∞)
  (hPhi : ∀ Gamma Delta q,
    Gamma.val.val.group.map (MulAut.conj q).toMonoidHom = Delta.val.val.group → Phi Gamma=Phi Delta)

/-- This is a quotient lift, not a value computed from arbitrary Quot.out. -/
def moduliScalar (L : Fin n → ℝ) : BorderedWP.Moduli P L → ℝ≥0∞ :=
  Quot.lift (fun rho => Phi (representedCoreGroup P L rho)) (by
    intro rho sigma hmark
    obtain ⟨q,hq⟩ := markingOrbit_group_conjugacy P L rho sigma hmark
    exact hPhi (representedCoreGroup P L rho) (representedCoreGroup P L sigma) q hq)

@[simp] theorem moduliScalar_toModuli (L : Fin n → ℝ)
    (rho : BorderedWP.MarkedRepresentation P L) :
    moduliScalar P Phi hPhi L (BorderedWP.toModuli rho)=Phi (representedCoreGroup P L rho) := rfl

/-- The SAME actual holonomy core group on the existing varying-length face. -/
def totalRepresentedCoreGroup {Z : Set (Fin n)} (rho : TotalRepresentation P Z) :
    {Gamma : SurfaceGroup // (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty} :=
  ⟨representationImage R rho.val.2 rho.property.discrete rho.property.torsionFree,
    rho.property.core_interior_nonempty⟩

/-- One scalar on the actual TOTAL quotient; independent slice choices are
not assembled into an invented jointly measurable function. -/
def totalModuliScalar (Z : Set (Fin n)) : TotalModuli P Z → ℝ≥0∞ :=
  Quot.lift (fun rho => Phi (totalRepresentedCoreGroup P rho)) (by
    intro rho sigma hmark
    obtain ⟨_hL,a,_ha,c,hc⟩ := hmark
    apply hPhi (totalRepresentedCoreGroup P rho) (totalRepresentedCoreGroup P sigma) c⁻¹
    exact range_conjugacy_of_precomposition rho.val.2 sigma.val.2 a c hc)

@[simp] theorem totalModuliScalar_moduliSlice {Z : Set (Fin n)} (L : LengthFace n Z)
    (X : BorderedWP.Moduli P L.val) :
    totalModuliScalar P Phi hPhi Z (moduliSlice P L X)=moduliScalar P Phi hPhi L.val X := by
  induction X using Quot.inductionOn with
  | h rho => rfl

/-- Explicit remaining scalar topological-quotient Borel goal. This definition
has NO inhabitant here and is not a new source field or assumed paper result. -/
def TotalScalarBorelTarget (Z : Set (Fin n)) : Prop :=
  @Measurable (TotalModuli P Z) ℝ≥0∞ (borel (TotalModuli P Z)) inferInstance
    (fun X : TotalModuli P Z => totalModuliScalar P Phi hPhi Z X)

section SameG
universe u v w
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {g : ℕ} {hs : WP.Stable g n} (S : ClassicalWPTypeSource B g n hs)
  (D : ClassicalBorderedTypeSource S)

/-- SAME-G scalar is defined via the EXISTING full source equivalence. No
alternate positive-boundary model or probability measure is introduced. -/
def sameGScalar
    (Phi : {Gamma : SurfaceGroup // (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty} → ℝ≥0∞)
    (hPhi : ∀ Gamma Delta q,
      Gamma.val.val.group.map (MulAut.conj q).toMonoidHom = Delta.val.val.group → Phi Gamma=Phi Delta)
    (L : Fin n → ℝ) (hL : ∀ i, 0≤L i) : G.Moduli g n L → ℝ≥0∞ :=
  moduliScalar S.referencePeripheral Phi hPhi L ∘ (D.toOriginal L hL).symm

@[simp] theorem sameGScalar_toOriginal
    (Phi : {Gamma : SurfaceGroup // (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty} → ℝ≥0∞)
    (hPhi : ∀ Gamma Delta q,
      Gamma.val.val.group.map (MulAut.conj q).toMonoidHom = Delta.val.val.group → Phi Gamma=Phi Delta)
    (L : Fin n → ℝ) (hL : ∀ i, 0≤L i) (X : BorderedWP.Moduli S.referencePeripheral L) :
    sameGScalar S D Phi hPhi L hL (D.toOriginal L hL X)=
      moduliScalar S.referencePeripheral Phi hPhi L X := by
  simp [sameGScalar]

end SameG
end WP.V5.ActualCutFibres
