import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechObstructionRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenResidueSectionLift

/-! On the literal two opens, the overlap difference quotient computes
finite linear Čech cohomology in degree one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

variable {R : Type} [CommRing R] {X : AlgebraicGeometry.Scheme.{0}}
  (F : TopCat.Sheaf (ModuleCat R) X) (O : Bool → X.Opens)

private abbrev label (i : Fin 2) : Bool := decide (i = 1)

private abbrev U (i : Fin 2) : X.Opens := O (label i)

private abbrev cechSections (V : X.Opens) := F.obj.obj (op V)

private abbrev cechRes {W V : X.Opens} (h : V ≤ W) :
    cechSections F W →ₗ[R] cechSections F V := (F.obj.map (homOfLE h).op).hom

private theorem cechRes_refl {W : X.Opens} (z : cechSections F W) :
    cechRes F (le_refl W) z = z := by
  change F.obj.map ((𝟙 W).op) z = z
  simp

private abbrev T := actualTwoOpenObstructionOnRefinement F O (U O) label (fun _ => le_rfl)

private theorem finTwo_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private theorem diagonal_zero (z : openCoverOneCocycleSubmodule F (U O)) (i : Fin 2) :
    z.val i i = 0 := by
  have h := z.property i i i (U O i ⊓ U O i) inf_le_left inf_le_left inf_le_left
  change cechRes F (le_refl _) (z.val i i) + cechRes F (le_refl _) (z.val i i) =
    cechRes F (le_refl _) (z.val i i) at h
  simp only [cechRes_refl] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

private theorem antisymmetry (z : openCoverOneCocycleSubmodule F (U O)) :
    cechRes F ((inf_comm (O false) (O true)).le) (z.val 1 0) = -(z.val 0 1) := by
  have h := z.property 0 1 0 (O false ⊓ O true) inf_le_left inf_le_right inf_le_left
  change cechRes F (le_refl (O false ⊓ O true)) (z.val 0 1) +
    cechRes F ((inf_comm (O false) (O true)).le) (z.val 1 0) =
      cechRes F (show O false ⊓ O true ≤ O false ⊓ O false from le_inf inf_le_left inf_le_left)
        (z.val 0 0) at h
  rw [cechRes_refl, diagonal_zero, map_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private theorem surjective_obstruction : Function.Surjective (T F O) := by
  intro y
  obtain ⟨z, rfl⟩ := (LinearMap.range (openCoverZeroLinearDifferential F (U O))).mkQ_surjective y
  refine ⟨-z.val 0 1, ?_⟩
  apply congrArg (LinearMap.range (openCoverZeroLinearDifferential F (U O))).mkQ
  apply Subtype.ext
  funext i j
  rcases finTwo_cases i with rfl | rfl <;> rcases finTwo_cases j with rfl | rfl
  · exact (diagonal_zero F O z 0).symm
  · change -(cechRes F (le_refl _) (-z.val 0 1)) = _
    rw [cechRes_refl, neg_neg]
  · change cechRes F ((inf_comm (O true) (O false)).le) (-z.val 0 1) = _
    rw [← antisymmetry F O z]
    change (F.obj.map (homOfLE (inf_comm (O true) (O false)).le).op)
      ((F.obj.map (homOfLE (inf_comm (O false) (O true)).le).op) (z.val 1 0)) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact cechRes_refl F _
  · exact (diagonal_zero F O z 1).symm

private theorem range_difference_le_kernel :
    LinearMap.range (actualTwoOpenDifference F O) ≤ (T F O).ker := by
  rintro _ ⟨⟨a, b⟩, rfl⟩
  change (LinearMap.range (openCoverZeroLinearDifferential F (U O))).mkQ _ = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let s (i : Fin 2) : cechSections F (U O i) := if h : i = 0 then h.symm ▸ a else
    (show i = 1 by fin_cases i <;> simp_all).symm ▸ b
  refine ⟨s, ?_⟩
  apply Subtype.ext
  funext i j
  rcases finTwo_cases i with rfl | rfl <;> rcases finTwo_cases j with rfl | rfl
  · change cechRes F inf_le_left (s 0) - cechRes F inf_le_right (s 0) = 0
    exact sub_self _
  · change cechRes F inf_le_left (s 0) - cechRes F inf_le_right (s 1) =
      -(cechRes F (le_refl _) (actualTwoOpenDifference F O (a, b)))
    rw [cechRes_refl]
    simp [s, actualTwoOpenDifference, neg_sub, cechRes]
    rfl
  · change cechRes F inf_le_left (s 1) - cechRes F inf_le_right (s 0) =
      cechRes F ((inf_comm (O true) (O false)).le) (actualTwoOpenDifference F O (a, b))
    have hs₀ : s 0 = a := rfl
    have hs₁ : s 1 = b := rfl
    rw [hs₀, hs₁]
    change cechRes F inf_le_left b - cechRes F inf_le_right a =
      cechRes F ((inf_comm (O true) (O false)).le)
        (cechRes F inf_le_right b - cechRes F inf_le_left a)
    rw [map_sub]
    congr 1 <;> rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] <;> rfl
  · change cechRes F inf_le_left (s 1) - cechRes F inf_le_right (s 1) = 0
    exact sub_self _

/-- A finite actual overlap difference quotient makes the actual linear
Čech first cohomology on these same two opens finite. -/
theorem actualTwoOpenCechLinearH1_finite_of_differenceQuotient
    (h : Module.Finite R (cechSections F (O false ⊓ O true) ⧸
      LinearMap.range (actualTwoOpenDifference F O))) :
    Module.Finite R (OpenCoverLinearCechH1 F (U O)) := by
  let P := LinearMap.range (actualTwoOpenDifference F O)
  let w := P.liftQ (T F O) (range_difference_le_kernel F O)
  let := h
  apply Module.Finite.of_surjective w
  intro y
  obtain ⟨x, hx⟩ := surjective_obstruction F O y
  exact ⟨P.mkQ x, hx⟩

private theorem kernel_obstruction_le_range_difference :
    (T F O).ker ≤ LinearMap.range (actualTwoOpenDifference F O) := by
  intro z hz
  change (LinearMap.range (openCoverZeroLinearDifferential F (U O))).mkQ _ = 0 at hz
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
  obtain ⟨s, hs⟩ := hz
  have h := congrFun (congrFun (congrArg Subtype.val hs) 0) 1
  change cechRes F inf_le_left (s 0) - cechRes F inf_le_right (s 1) =
    -(cechRes F (le_refl _) z) at h
  rw [cechRes_refl] at h
  refine ⟨(s 0, s 1), ?_⟩
  change cechRes F inf_le_right (s 1) - cechRes F inf_le_left (s 0) = z
  exact neg_injective (by rwa [neg_sub])

/-- The actual first linear Čech cohomology on the two original opens is
the quotient of the actual overlap sections by the two restrictions. -/
def actualTwoOpenCechQuotientEquivH1 :
    (cechSections F (O false ⊓ O true) ⧸
        LinearMap.range (actualTwoOpenDifference F O)) ≃ₗ[R]
      OpenCoverLinearCechH1 F (U O) := by
  let P := LinearMap.range (actualTwoOpenDifference F O)
  have hP : P = (T F O).ker :=
    le_antisymm (range_difference_le_kernel F O) (kernel_obstruction_le_range_difference F O)
  change (cechSections F (O false ⊓ O true) ⧸ P) ≃ₗ[R] _
  rw [hP]
  exact (T F O).quotKerEquivOfSurjective (surjective_obstruction F O)

end WP.AlgebraicGeometry.AffineH1
