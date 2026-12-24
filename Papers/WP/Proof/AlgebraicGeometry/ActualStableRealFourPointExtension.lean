import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFundamentalPairing
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFourMarkedProjectiveCover

/-! The proper projective families of four-pointed curves give the valuative lifting property. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open ComplexEtale WP.Geometry.Cohomology
variable (hr : 2 < 2 * g + n)

open Filter ComplexEtale.Ultra
local notation:max "pt " R:max => Spec (CommRingCat.of R)


open WP.Geometry WP.Geometry.GlobalFourMarked

theorem Valuative.of_proper_parameters
    (h : ∀ (L : Type) [Field L] [IsAlgClosed L] (u : pt L ⟶ K)
      (D : StableMarkedCurveFamily (pt L) g n),
      ∃ (W : Scheme.{0}) (p : W ⟶ K) (_ : IsProper p)
        (B : StableMarkedCurveFamily W g n) (x : pt L ⟶ W),
        x ≫ p = u ∧ Nonempty (D ⟶ cartesianStableFamily B x)) : Valuative g n := by
  intro V L _ _ _ _ _ _ _ _ D
  let f := Spec.algebraMap V L
  obtain ⟨W,p,hp,B,x,hx,⟨e⟩⟩ := h L (f ≫ Spec.algebraMap ℂ V) D
  let Q : ValuativeCommSq p :=
    { R := V, «K» := L, i₁ := x, i₂ := Spec.algebraMap ℂ V, commSq := ⟨hx⟩ }
  rw [IsProper.eq_valuativeCriterion] at hp
  have hv : ValuativeCriterion p := hp.1.1.1
  obtain ⟨y, hy, _⟩ := (hv.existence Q).exists_lift
  have eq : f ≫ y = x := hy
  exact ⟨cartesianStableFamily B y,⟨e ≫ eqToHom (congrArg (cartesianStableFamily B) eq.symm) ≫
    ((cartesianStableFamilyComposition y f).app B).inv⟩⟩

theorem four_valuative : Valuative 0 4 := by
  apply Valuative.of_proper_parameters
  intro L _ _ u D
  obtain ⟨π,x,hx,⟨e⟩⟩ := FourChart.geometric_lift u D (𝟙 _)
  exact ⟨_, _, ProjectiveLineRigidity.lineStructure_proper ℂ,
    FourChart.chart π,x,hx.symm.trans (Category.id_comp _),
    ⟨(cartesianStableFamilyIdentity.app D).inv ≫ e⟩⟩

theorem four_compact {d : ℕ} (P : Pieces (families (g := 0) (n := 4) (by decide)) d) :
    CompactSpace P.Orbits :=
  compact_of_valuative _ P four_valuative


end WP.AlgebraicGeometry.MarkedCurves.StableReal
