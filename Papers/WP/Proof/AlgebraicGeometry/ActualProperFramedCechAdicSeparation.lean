import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalModuleFrameScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteOrderedCechComplex
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModulePullbackSections
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenModuleRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualProperResidueCoverWindow
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionCoordinates
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Filtration

/-! Adic separation of actual degree-zero cycles on a proper framed family. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R]
  {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R)) (M : X.Modules)

private abbrev G := (affineGroundModuleSheafFunctor q).obj M
private abbrev m := IsLocalRing.maximalIdeal R

set_option maxHeartbeats 1300000 in
-- The ground action and the actual affine section-ring action have the same underlying carrier.
/-- On a genuine affine frame, a section lying in all powers of the maximal ideal
vanishes on one basic open containing the entire closed fibre of that frame. -/
theorem actualFramedAffineSection_vanishes_near_closedFibre [IsLocallyNoetherian X]
    {U : X.Opens} (hU : IsAffineOpen U)
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))
    (z : (G q M).obj.obj (op U))
    (hz : ∀ n : ℕ, z ∈ m (R := R) ^ n • (⊤ : Submodule R ((G q M).obj.obj (op U)))) :
    ∃ (V : X.Opens) (h : V ≤ U),
      (∀ x ∈ U, q x = IsLocalRing.closedPoint R → x ∈ V) ∧
      (G q M).obj.map (homOfLE h).op z = 0 := by
  let A := Γ(X, U)
  let c := affineGroundConstants q U
  let J := (m (R := R)).map c.hom
  let a : Γ(M, U) := z
  let : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let : Module.Finite A Γ(M, U) := Module.Finite.equiv (actualOpenFrameSections e le_rfl).symm
  have hA (n : ℕ) : a ∈ J ^ n • (⊤ : Submodule A Γ(M, U)) := by
    rw [show J = (m (R := R)).map c.hom from rfl, ← Ideal.map_pow]
    refine Submodule.smul_induction_on
      (p := fun y : (G q M).obj.obj (op U) => (show Γ(M, U) from y) ∈
        ((m (R := R) ^ n).map c.hom) • (⊤ : Submodule A Γ(M, U))) (hz n) ?_ ?_
    · intro r hr y _
      rw [affineGroundModuleSheafFunctor_smul q M U r y]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem c.hom hr) Submodule.mem_top
    · intro b d hb hd
      exact Submodule.add_mem _ hb hd
  have hInf : a ∈ (⨅ n : ℕ, J ^ n • ⊤ : Submodule A Γ(M, U)) := by
    rw [Submodule.mem_iInf]
    exact hA
  obtain ⟨r, hr⟩ := (J.mem_iInf_smul_pow_eq_bot_iff a).mp hInf
  let t : A := 1 - (r : A)
  have ht : t • a = 0 := by rw [show t = 1 - (r : A) from rfl, sub_smul, one_smul, hr, sub_self]
  refine ⟨X.basicOpen t, X.basicOpen_le t, ?_, ?_⟩
  · intro x hx hqx
    let p := hU.isoSpec.hom ⟨x, hx⟩
    have hpx : hU.fromSpec p = x :=
      congrArg (fun a : U.toScheme ⟶ X => a ⟨x, hx⟩) hU.isoSpec_hom_fromSpec
    have hc : Spec.map c = hU.fromSpec ≫ q := by
      rw [show c = affineGroundConstants q U from rfl,
        ← specPreimage_affineGroundConstants hU, Spec.map_preimage]
    have hp : PrimeSpectrum.comap c.hom p = IsLocalRing.closedPoint R := by
      change Spec.map c p = IsLocalRing.closedPoint R
      rw [hc, Scheme.Hom.comp_apply, hpx, hqx]
    have hJ : J ≤ p.asIdeal :=
      Ideal.map_le_iff_le_comap.mpr (le_of_eq (congrArg PrimeSpectrum.asIdeal hp).symm)
    have hnot : t ∉ p.asIdeal := by
      intro ht'
      have hh := p.asIdeal.add_mem ht' (hJ r.property)
      exact p.isPrime.one_notMem (by simpa only [t, sub_add_cancel] using hh)
    rw [← hpx, ← Scheme.Hom.mem_preimage, hU.fromSpec_preimage_basicOpen]
    exact hnot
  · let h := X.basicOpen_le t
    change openModuleRestriction M h a = 0
    have hu : IsUnit (openCoefficientRestriction h t) := X.toRingedSpace.isUnit_res_basicOpen t
    apply hu.smul_eq_zero.mp
    rw [← (openModuleRestriction M h).map_smulₛₗ, ht, map_zero]

variable [IsNoetherianRing R] {l : ℕ} (U : Fin l → X.Opens)

set_option maxHeartbeats 950000 in
-- The restriction comparison uses the original ground sheaf on the smaller basic opens.
/-- A proper family over a local Noetherian ring has separated global sections
on a framed affine cover, even when the individual affine coordinate rings are infinite over R. -/
theorem actualProperFramedSection_eq_zero_of_forall_pow [IsProper q]
    (hCover : iSup U = ⊤) (hAff : ∀ i, IsAffineOpen (U i))
    (hFrame : ∀ i, M.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)))
    (s : (G q M).obj.obj (op ⊤))
    (hs : ∀ i (n : ℕ), (G q M).obj.map (homOfLE (show U i ≤ ⊤ from le_top)).op s ∈
      m (R := R) ^ n • (⊤ : Submodule R ((G q M).obj.obj (op (U i))))) :
    s = 0 := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  choose W hW hNear hZero using fun i =>
    actualFramedAffineSection_vanishes_near_closedFibre q M (hAff i) (hFrame i) _ (hs i)
  have hAll : Set.range (q.fiberι (IsLocalRing.closedPoint R)) ⊆ (iSup W : X.Opens) := by
    rw [q.range_fiberι]
    intro x hx
    have h : x ∈ iSup U := by rw [hCover]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h
    exact Opens.mem_iSup.mpr ⟨i, hNear i x hi hx⟩
  obtain ⟨V, hv, hV⟩ :=
    actualProper_residueFibre_open_neighbourhood q (IsLocalRing.closedPoint R) (iSup W) hAll
  have hTop : (⊤ : X.Opens) ≤ iSup W := by
    intro x _
    exact hV ((IsLocalRing.specializes_closedPoint (q x)).mem_open V.isOpen hv)
  apply (G q M).eq_of_locally_eq' W ⊤ (fun _ => homOfLE le_top) hTop
  intro i
  have h := hZero i
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp] at h
  rw [map_zero]
  exact h

set_option maxHeartbeats 1000000 in
-- Evaluate a genuine ordered cochain at each singleton and then use the preceding properness lemma.
/-- A true ordered degree-zero cycle in every maximal-ideal power is zero.
The affine terms only have to be finite over their own frame rings. -/
theorem actualProperFramedCechCycle_eq_zero_of_forall_pow [IsProper q]
    (hCover : iSup U = ⊤) (hAff : ∀ i, IsAffineOpen (U i))
    (hFrame : ∀ i, M.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)))
    (z : (actualFiniteOrderedCechComplex (G q M) U).X 0)
    (hCycle : (actualFiniteOrderedCechComplex (G q M) U).d 0 1 z = 0)
    (hz : ∀ n : ℕ, z ∈ m (R := R) ^ n •
      (⊤ : Submodule R ((actualFiniteOrderedCechComplex (G q M) U).X 0))) : z = 0 := by
  obtain ⟨s, hs⟩ := exists_topSection_of_actualOrderedCechCycle (G q M) U hCover z hCycle
  have hTop : actualFiniteOrderedCech_topCochain (G q M) U s = z := funext hs
  have hZero : s = 0 := by
    apply actualProperFramedSection_eq_zero_of_forall_pow q M U hCover hAff hFrame
    intro i n
    let w : {f : Fin 1 → Fin l // StrictMono f} :=
      ⟨fun _ => i, fun a b hab => (hab.ne (Subsingleton.elim a b)).elim⟩
    let W := ⨅ j, U (w.val j)
    have hW : W = U i := le_antisymm (iInf_le _ 0) (le_iInf fun _ => le_rfl)
    let ev : (actualFiniteOrderedCechComplex (G q M) U).X 0 →ₗ[R]
        (G q M).obj.obj (op W) :=
      { toFun := fun a => a w
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h : ev z ∈ m (R := R) ^ n • (⊤ : Submodule R ((G q M).obj.obj (op W))) :=
      (Submodule.smul_top_le_comap_smul_top _ ev) (hz n)
    rw [← hTop] at h
    change (G q M).obj.map (homOfLE (show W ≤ ⊤ from le_top)).op s ∈
      m (R := R) ^ n • (⊤ : Submodule R ((G q M).obj.obj (op W))) at h
    rwa [hW] at h
  rw [← hTop, hZero, map_zero]

end WP.AlgebraicGeometry.MarkedCurves
