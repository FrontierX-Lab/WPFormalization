import Papers.WP.Proof.AlgebraicGeometry.ActualClosedFibreInjectivityAtPrimes
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleAffineFlat
import Papers.WP.Proof.AlgebraicGeometry.ActualProperFramedCechPrimeSeparation

/-! Vanishing of global sections propagates from the closed fibre to each prime fibre. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TensorProduct
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R))
  (M : X.Modules) {l : ℕ} (U : Fin l → X.Opens)

private abbrev C := actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor q).obj M) U
private abbrev d := ((C q M U).d 0 1).hom

private theorem framedCochain_flat [Flat q] [X.IsSeparated]
    (hAff : ∀ i, IsAffineOpen (U i))
    (F : ∀ i, M.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i))) (n : ℕ) :
    Module.Flat R ((C q M U).X n) := by
  apply actualFiniteOrderedCechComplex_flat
  intro s _
  let W := ⨅ j, U (s j)
  let e := actualOpenFrame_restrict (iInf_le (fun i => U (s i)) 0) (F (s 0))
  let f : M.restrict W.ι ≅ SheafOfModules.unit W.toScheme.ringCatSheaf :=
    ((Scheme.Modules.overFunctorEquiv W).app M).symm ≪≫
      (Scheme.Modules.overEquiv W).functor.mapIso e ≪≫
      (Scheme.Modules.overFunctorEquiv W).app (SheafOfModules.unit X.ringCatSheaf) ≪≫
      Scheme.Modules.restrictUnitIso W.ι
  exact actualGroundFramedAffineSections_flat q (IsAffineOpen.iInf (fun i => hAff (s i))) f

set_option maxHeartbeats 1700000 in
-- The tensor differential and both sheaf restriction maps use the chosen actual Cartesian square.
/-- The original pullback line has no nonzero section precisely when the degree-zero
differential of its original finite affine cover is injective after scalar extension. -/
theorem actualFramedCech_injective_iff_subsingleton_sections [X.IsSeparated]
    (hCover : iSup U = ⊤) (hAff : ∀ i, IsAffineOpen (U i))
    (F : ∀ i, M.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)))
    {S : Type} [CommRing S] [Algebra R S] {Y : Scheme.{0}} {g : Y ⟶ X}
    {p : Y ⟶ Spec (CommRingCat.of S)} (H : IsPullback g p q (Spec.algebraMap R S))
    (N : Y.Modules) (e : (Scheme.Modules.pullback g).obj M ≅ N) :
    Function.Injective ((d q M U).lTensor S) ↔ Subsingleton Γ(N, ⊤) := by
  let : M.IsLocallyFree := actualModule_locallyFree_of_finiteOpenFrames M U hCover F
  let V := fun i => g ⁻¹ᵁ U i
  let G := (affineGroundModuleSheafFunctor p).obj N
  let T := actualFiniteOrderedCechComplex G V
  let u (j : ℕ) := actualGroundPullbackOrderedCechTensor q p g H.w M N e.hom U j
  have hV : iSup V = ⊤ := g.iSup_preimage_eq_top hCover
  have hBij (j : ℕ) : Function.Bijective (u j) := by
    apply actualGroundPullbackOrderedCechTensor_bijective
    intro s
    exact actualGroundPullbackSectionTensor_bijective_of_affine H M N e.hom _
      (IsAffineOpen.iInf (fun i => hAff (s.val i)))
  have comm (z : S ⊗[R] (C q M U).X 0) :
      u 1 ((d q M U).lTensor S z) = T.d 0 1 (u 0 z) :=
    actualGroundPullbackOrderedCechTensor_differential q p g H.w M N e.hom U 0 z
  let a := actualFiniteOrderedCech_topCochain G V
  constructor
  · intro hinj
    have zero (s : G.obj.obj (op ⊤)) : a s = 0 := by
      obtain ⟨z, hz⟩ := (hBij 0).surjective (a s)
      have hdiff : (d q M U).lTensor S z = 0 := by
        apply (hBij 1).injective
        rw [comm, hz, map_zero]
        exact actualFiniteOrderedCech_topCochain_cycle G V s
      rw [← hz, hinj (hdiff.trans (map_zero _).symm), map_zero]
    exact ⟨fun x y => actualFiniteOrderedCech_topCochain_injective G V hV
      ((zero x).trans (zero y).symm)⟩
  · intro h
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have hc : T.d 0 1 (u 0 z) = 0 := by rw [← comm, hz, map_zero]
    obtain ⟨s, hs⟩ := exists_topSection_of_actualOrderedCechCycle G V hV (u 0 z) hc
    have hs' : a s = u 0 z := funext hs
    have hzero : s = 0 := h.elim _ _
    apply (hBij 0).injective
    rw [← hs', hzero, map_zero, map_zero]

variable [IsLocalRing R] [IsNoetherianRing R] [IsProper q] [Flat q]

/-- On a proper flat family over a Noetherian local base, injectivity of the
degree-zero differential on the closed fibre persists at every prime. -/
theorem actualProperFramedCech_injective_residue_of_closed
    (hCover : iSup U = ⊤) (hAff : ∀ i, IsAffineOpen (U i))
    (F : ∀ i, M.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)))
    (h : Function.Injective ((d q M U).lTensor (IsLocalRing.ResidueField R)))
    (I : Ideal R) [I.IsPrime] : Function.Injective ((d q M U).lTensor I.ResidueField) := by
  let : X.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  let : Module.Flat R ((C q M U).X 1) := framedCochain_flat q M U hAff F 1
  exact actualClosedFibreInjective_residue_of_separatedCycles (d q M U)
    (IsLocalRing.maximalIdeal R) h I
    (actualProperFramedCech_quotientCycle_eq_zero_of_forall_pow M U q hCover hAff F I)

/-- Vanishing on the closed fibre implies vanishing on every prime fibre of the
same line. The two isomorphisms may use the family's own chosen pullback models. -/
theorem actualProperFramedSections_subsingleton_residue_of_closed
    (hCover : iSup U = ⊤) (hAff : ∀ i, IsAffineOpen (U i))
    (F : ∀ i, M.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)))
    {Y : Scheme.{0}} {g : Y ⟶ X} {p : Y ⟶ Spec (CommRingCat.of (IsLocalRing.ResidueField R))}
    (H : IsPullback g p q (Spec.algebraMap R (IsLocalRing.ResidueField R)))
    (N : Y.Modules) (e : (Scheme.Modules.pullback g).obj M ≅ N)
    (h : Subsingleton Γ(N, ⊤)) (I : Ideal R) [I.IsPrime]
    {Z : Scheme.{0}} {j : Z ⟶ X} {r : Z ⟶ Spec (CommRingCat.of I.ResidueField)}
    (H' : IsPullback j r q (Spec.algebraMap R I.ResidueField))
    (P : Z.Modules) (e' : (Scheme.Modules.pullback j).obj M ≅ P) : Subsingleton Γ(P, ⊤) := by
  let : X.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  have h0 := (actualFramedCech_injective_iff_subsingleton_sections q M U hCover hAff F H N e).mpr h
  apply (actualFramedCech_injective_iff_subsingleton_sections q M U hCover hAff F H' P e').mp
  exact actualProperFramedCech_injective_residue_of_closed q M U hCover hAff F h0 I

end WP.AlgebraicGeometry.MarkedCurves
