import Papers.WP.Proof.Local.ActualCutFibres.QuotientScalar

/-! Exact NORMAL regularity goals for the fixed actual holonomy quotient.
ImageBorel proves Goal1 separately; Goal2 remains unproved. Neither is
installed as an external admission here. These generic goals quantify
no support graph, tuple, frame statistic, perimeter, probability or bound.
The lemma is only measure-theoretic composition and does NOT prove either
normal goal or the actual support-fibre's complete Borel descent. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.ActualCutFibres
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)

def TotalGroupMapBorelTarget (Z : Set (Fin n)) : Prop :=
  @Measurable (TotalRepresentation P Z)
    {Gamma : SurfaceGroup // (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty}
    (borel (TotalRepresentation P Z)) inferInstance (fun rho : TotalRepresentation P Z => totalRepresentedCoreGroup P rho)

def TotalQuotientBorelTarget (Z : Set (Fin n)) : Prop :=
  MeasurableSpace.map
    (fun rho : TotalRepresentation P Z => (Quot.mk (@TotalMarkingOrbit R n P Z) rho : TotalModuli P Z))
    (borel (TotalRepresentation P Z)) = borel (TotalModuli P Z)

/-- No result is placed in a normal SOURCE FIELD: these fixed-formula generic
facts are kept as explicit goals, with Goal1 later proved by ImageBorel.
The proof below only states precisely
how their actual future proofs would discharge the total scalar Borel goal. -/
theorem totalScalar_measurable_of_normal_goals
    (Phi : {Gamma : SurfaceGroup // (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty} → ℝ≥0∞)
    (hPhi : ∀ Gamma Delta q,
      Gamma.val.val.group.map (MulAut.conj q).toMonoidHom = Delta.val.val.group → Phi Gamma=Phi Delta)
    (hPhiMeas : Measurable Phi) (Z : Set (Fin n))
    (hGroup : TotalGroupMapBorelTarget P Z) (hQuot : TotalQuotientBorelTarget P Z) :
    TotalScalarBorelTarget P Phi hPhi Z := by
  change @Measurable (TotalModuli P Z) ℝ≥0∞ (borel (TotalModuli P Z)) inferInstance
    (fun X : TotalModuli P Z => totalModuliScalar P Phi hPhi Z X)
  change MeasurableSpace.map _ _ = _ at hQuot
  rw [←hQuot]
  change @Measurable (TotalRepresentation P Z) ℝ≥0∞
    (borel (TotalRepresentation P Z)) inferInstance
      (fun rho : TotalRepresentation P Z => Phi (totalRepresentedCoreGroup P rho))
  exact hPhiMeas.comp hGroup

end WP.V5.ActualCutFibres
