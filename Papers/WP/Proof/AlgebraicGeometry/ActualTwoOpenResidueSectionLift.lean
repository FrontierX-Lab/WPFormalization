import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechDifferenceFromH1
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeFibreBijection

/-! Exact lifting and gluing of original sections on a two-open model over a
local base, using the true first cohomology of the residue sheaf. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineH1

private abbrev moduleRestrict {R : Type} [CommRing R] {X : TopCat.{0}}
    (F : TopCat.Sheaf (ModuleCat.{0} R) X) {U V : Opens X} (h : V ≤ U) :
    F.obj.obj (op U) →ₗ[R] F.obj.obj (op V) :=
  (F.obj.map (homOfLE h).op).hom

private abbrev additiveUnderlying {R : Type} [CommRing R] {X : TopCat.{0}}
    (F : TopCat.Sheaf (ModuleCat.{0} R) X) : AdditiveSheaves X :=
  (forgetCoefficients (J := Opens.grothendieckTopology X)).obj F

/-- The difference uses literal sections and restrictions of the specified opens. -/
def actualTwoOpenDifference {R : Type} [CommRing R] {X : TopCat.{0}}
    (F : TopCat.Sheaf (ModuleCat.{0} R) X) (U : Bool → Opens X) :
    (F.obj.obj (op (U false)) × F.obj.obj (op (U true))) →ₗ[R]
      F.obj.obj (op (U false ⊓ U true)) :=
  (moduleRestrict F inf_le_right).comp (LinearMap.snd _ _ _) -
    (moduleRestrict F inf_le_left).comp (LinearMap.fst _ _ _)

/-- A pair in the kernel of the actual difference glues to a section of the
same original sheaf. -/
theorem exists_topSection_of_actualTwoOpenDifference_zero
    {R : Type} [CommRing R] {X : TopCat.{0}} (F : TopCat.Sheaf (ModuleCat.{0} R) X)
    (U : Bool → Opens X) (hU : iSup U = ⊤) {s : F.obj.obj (op (U false)) × F.obj.obj (op (U true))}
    (hs : actualTwoOpenDifference F U s = 0) :
    ∃ a : F.obj.obj (op ⊤),
      moduleRestrict F le_top a = s.1 ∧ moduleRestrict F le_top a = s.2 := by
  let x : ∀ b, F.obj.obj (op (U b))
    | false => s.1
    | true => s.2
  change moduleRestrict F inf_le_right s.2 - moduleRestrict F inf_le_left s.1 = 0 at hs
  let A := additiveUnderlying F
  have hCompat (W : Opens X) (h₀ : W ≤ U false) (h₁ : W ≤ U true) :
      abRes A h₀ s.1 = abRes A h₁ s.2 := by
    have hv : abRes A inf_le_right s.2 = abRes A inf_le_left s.1 := sub_eq_zero.mp hs
    have hc := congrArg (abRes A (le_inf h₀ h₁)) hv.symm
    simpa only [abRes_abRes] using hc
  have h : TopCat.Presheaf.IsCompatible F.obj U x := by
    intro i j
    cases i <;> cases j
    · exact congrArg (fun k => F.obj.map k (x false)) (Subsingleton.elim _ _)
    · exact hCompat _ inf_le_left inf_le_right
    · exact (hCompat _ inf_le_right inf_le_left).symm
    · exact congrArg (fun k => F.obj.map k (x true)) (Subsingleton.elim _ _)
  obtain ⟨a,ha,_⟩ := TopCat.Sheaf.existsUnique_gluing' F U ⊤
    (fun _ => homOfLE le_top) (by rw [hU]) x h
  exact ⟨a,ha false,ha true⟩

/-- Over a local base, genuine finite-cokernel Čech comparison data and the
actual vanishing of the residue sheaf's first cohomology lift each original
residue section to a section of the original sheaf. -/
theorem exists_topSection_lift_of_actualTwoOpenResidueH1_zero
    {R : Type} [CommRing R] [IsLocalRing R] {X Y : TopCat.{0}}
    (F : TopCat.Sheaf (ModuleCat.{0} R) X)
    (G : TopCat.Sheaf (ModuleCat.{0} (IsLocalRing.ResidueField R)) Y)
    (U : Bool → Opens X) (V : Bool → Opens Y) (hU : iSup U = ⊤) (hV : iSup V = ⊤)
    [HasExt.{0} (AdditiveSheaves Y)] (hH1 : Subsingleton ((additiveUnderlying G).H 1))
    [Module.Flat R (F.obj.obj (op (U false ⊓ U true)))]
    [Module.Finite R ((F.obj.obj (op (U false ⊓ U true))) ⧸
      LinearMap.range (actualTwoOpenDifference F U))]
    (e₀ : ((IsLocalRing.ResidueField R) ⊗[R]
        (F.obj.obj (op (U false)) × F.obj.obj (op (U true)))) ≃ₗ[IsLocalRing.ResidueField R]
      (G.obj.obj (op (V false)) × G.obj.obj (op (V true))))
    (e₁ : ((IsLocalRing.ResidueField R) ⊗[R] (F.obj.obj (op (U false ⊓ U true))))
      ≃ₗ[IsLocalRing.ResidueField R] G.obj.obj (op (V false ⊓ V true)))
    (hComm : ∀ x, e₁ ((actualTwoOpenDifference F U).lTensor (IsLocalRing.ResidueField R) x) =
      actualTwoOpenDifference G V (e₀ x))
    (s : G.obj.obj (op ⊤)) :
    ∃ a : F.obj.obj (op ⊤), e₀ ((1 : IsLocalRing.ResidueField R) ⊗ₜ[R]
        (moduleRestrict F (show U false ≤ ⊤ from le_top) a,
         moduleRestrict F (show U true ≤ ⊤ from le_top) a)) =
      (moduleRestrict G (show V false ≤ ⊤ from le_top) s,
       moduleRestrict G (show V true ≤ ⊤ from le_top) s) := by
  let k := IsLocalRing.ResidueField R
  let d := actualTwoOpenDifference F U
  let d' := actualTwoOpenDifference G V
  have hSurj' : Function.Surjective d' := by
    intro x
    obtain ⟨a,b,hab⟩ := exists_twoOpenCech_difference_of_nativeH1_zero
      (additiveUnderlying G) hH1 V hV x
    exact ⟨(a,b),hab⟩
  have hSurj : Function.Surjective (d.lTensor k) := by
    intro x
    obtain ⟨y,hy⟩ := hSurj' (e₁ x)
    exact ⟨e₀.symm y,e₁.injective (by rw [hComm, e₀.apply_symm_apply,hy])⟩
  let s' := (moduleRestrict G (show V false ≤ ⊤ from le_top) s,
    moduleRestrict G (show V true ≤ ⊤ from le_top) s)
  have hs' : d' s' = 0 := by
    change moduleRestrict G inf_le_right (moduleRestrict G le_top s) -
      moduleRestrict G inf_le_left (moduleRestrict G le_top s) = 0
    apply sub_eq_zero.mpr
    change abRes (additiveUnderlying G) inf_le_right (abRes (additiveUnderlying G) le_top s) =
      abRes (additiveUnderlying G) inf_le_left (abRes (additiveUnderlying G) le_top s)
    rw [abRes_abRes,abRes_abRes]
  let v : LinearMap.ker (d.lTensor k) := ⟨e₀.symm s', e₁.injective (by
    rw [hComm, e₀.apply_symm_apply, map_zero]
    exact hs')⟩
  obtain ⟨w,hw⟩ := liftRelativeCechCycle_of_residueSurjective d hSurj v
  obtain ⟨a,ha,hb⟩ := exists_topSection_of_actualTwoOpenDifference_zero F U hU w.property
  use a
  rw [ha,hb]
  have hw' : (1 : k) ⊗ₜ[R] (w.val.1,w.val.2) = e₀.symm s' := hw
  rw [hw', e₀.apply_symm_apply]

end WP.AlgebraicGeometry.AffineH1
